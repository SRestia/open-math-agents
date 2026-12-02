import OMAStatements.S_oeis_a089677



/-! The Fubini recurrence and the linear functionals dual to the rows. -/

noncomputable section
namespace A089677

open Polynomial OMA.S_oeis_a089677

private theorem series_relation :
    fubiniSeries * PowerSeries.exp ℚ = fubiniSeries + fubiniSeries - 1 := by
  have h : (2 - PowerSeries.exp ℚ) * fubiniSeries = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [show (2 : PowerSeries ℚ) = 1+1 by norm_num, map_sub, map_add, map_one, PowerSeries.constantCoeff_exp]; norm_num)
  linear_combination -h

theorem fubini_rec (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (n.choose k : ℚ) * fubini k =
      2 * fubini n - if n=0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) series_relation
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_exp,
    Algebra.algebraMap_self_apply] at h
  have hs : (∑ k ∈ Finset.range (n+1), (n.choose k : ℚ)*fubini k) =
      (∑ k ∈ Finset.range (n+1), PowerSeries.coeff k fubiniSeries *
        (1 / ((n-k).factorial : ℚ))) * n.factorial := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hnk := Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hk)
    have hrat : (n.choose k : ℚ) * k.factorial * (n-k).factorial = n.factorial := by
      exact_mod_cast hnk
    rw [← hrat]
    unfold fubini
    field_simp
  rw [hs, h]
  cases n <;> simp [fubini] <;> ring

theorem fubini_zero : fubini 0 = 1 := by
  have h := fubini_rec 0
  norm_num at h
  linarith

theorem one_le_fubini (n : ℕ) : 1 ≤ fubini n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [fubini_zero]
    | succ n =>
      have h := fubini_rec (n+1)
      rw [Finset.sum_range_succ] at h
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.succ_ne_zero, if_false, sub_zero] at h
      have h0 : (1 : ℚ) ≤ ∑ k ∈ Finset.range (n+1), ((n+1).choose k : ℚ) * fubini k := by
        have hle := Finset.single_le_sum
          (f := fun k => ((n+1).choose k : ℚ) * fubini k)
          (fun k hk => mul_nonneg (by positivity) (le_trans zero_le_one (ih k (Finset.mem_range.mp hk))))
          (Finset.mem_range.mpr (Nat.zero_lt_succ n))
        simpa [fubini_zero] using hle
      linarith

theorem sequence_nonneg (n : ℕ) : 0 ≤ sequence n := by
  have h : (-1 : ℚ)^n ≤ 1 := by
    rcases neg_one_pow_eq_or ℚ n with he | he <;> norm_num [he]
  unfold OMA.S_oeis_a089677.sequence
  linarith [one_le_fubini n]

def Phi (P : ℚ[X]) : ℚ := P.sum fun j a => a * fubini j
def phi (P : ℚ[X]) : ℚ := P.sum fun j a => a * sequence j

private def phiLinear : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun j =>
    { toFun := fun a : ℚ => a * fubini j
      map_add' := fun _ _ => add_mul _ _ _
      map_smul' := fun _ _ => by simp [mul_assoc] }

theorem Phi_add (P Q : ℚ[X]) : Phi (P+Q) = Phi P + Phi Q := phiLinear.map_add _ _
theorem Phi_sub (P Q : ℚ[X]) : Phi (P-Q) = Phi P - Phi Q := phiLinear.map_sub _ _
theorem Phi_smul (c : ℚ) (P : ℚ[X]) : Phi (C c*P) = c*Phi P := by
  rw [← smul_eq_C_mul]
  exact phiLinear.map_smul c P

theorem phi_eq (P : ℚ[X]) : phi P = (Phi P - P.eval (-1)) / 2 := by
  rw [phi, Phi, Polynomial.eval_eq_sum]
  simp only [Polynomial.sum_def, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold OMA.S_oeis_a089677.sequence
  ring

theorem phi_one_zero : phi 1 = 0 := by
  rw [phi_eq]
  have hf : Phi 1 = 1 := by
    change (1 : ℚ[X]).sum _ = _
    rw [← Polynomial.C_1, Polynomial.sum_C_index]
    · simp [fubini_zero]
    · simp
  simp [hf]

private theorem Phi_X_pow (n : ℕ) : Phi (X^n) = fubini n := by
  unfold Phi
  rw [Polynomial.X_pow_eq_monomial, Polynomial.sum_monomial_index]
  · simp
  · simp

private theorem Phi_one_add_X_pow (n : ℕ) :
    Phi ((1+X)^n) = 2*fubini n - if n=0 then 1 else 0 := by
  unfold Phi
  rw [Polynomial.sum_over_range' _ (fun _ => zero_mul _) (n+1)]
  · simpa only [Polynomial.coeff_one_add_X_pow] using fubini_rec n
  · rw [add_comm (1 : ℚ[X]) X, Polynomial.natDegree_pow, ← Polynomial.C_1 (R := ℚ), Polynomial.natDegree_X_add_C]
    omega

theorem Phi_comp (P : ℚ[X]) : Phi (P.comp (1+X)) = 2*Phi P - P.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Phi_add, hp, hq, Phi_add, Polynomial.eval_add]
    ring
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Phi_smul, Phi_smul, Phi_X_pow,
      Phi_one_add_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    cases n <;> simp <;> ring

end A089677

namespace A089677

open Polynomial OMA.S_oeis_a089677

noncomputable def powerSum (m : ℕ) : ℚ[X] :=
  C ((m+1 : ℚ)⁻¹) *
    ((Polynomial.bernoulli (m+1)).comp (1+X) - C ((Polynomial.bernoulli (m+1)).eval 1))

theorem powerSum_zero (m : ℕ) : (powerSum m).eval 0 = 0 := by
  simp [powerSum, eval_comp]

theorem powerSum_shift (m : ℕ) :
    (powerSum m).comp (1+X) = powerSum m + (1+X)^m := by
  apply Polynomial.funext
  intro x
  have h := Polynomial.bernoulli_eval_one_add (m+1) (1+x)
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at h
  simp only [powerSum, eval_comp, eval_add, eval_mul, eval_C, eval_sub, eval_one, eval_X, eval_pow]
  rw [h]
  field_simp
  ring

theorem difference_as_shift (m : ℕ) :
    difference m = (powerSum m + powerSum m) - (powerSum m).comp (1+X) := by
  rw [powerSum_shift]
  change powerSum m - (1+X)^m = _
  ring

theorem difference_at_neg_one (m : ℕ) : (difference m).eval (-1) = -2*(0:ℚ)^m := by
  have h := Polynomial.bernoulli_eval_one_add (m+1) 0
  simp only [add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at h
  simp only [difference, eval_sub, eval_mul, eval_C, eval_comp, eval_pow, eval_add, eval_one,
    eval_X, add_neg_cancel]
  rw [h]
  field_simp
  ring

end A089677

namespace A089677

open Polynomial OMA.S_oeis_a089677
open scoped Matrix

private theorem bernoulli_natDegree_eq (n : ℕ) :
    (Polynomial.bernoulli n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      simp [coeff_bernoulli, Nat.not_le_of_gt hj]
  · simp [coeff_bernoulli]

private theorem translated_degree (n : ℕ) :
    ((Polynomial.bernoulli n).comp (1 + X)).natDegree = n := by
  simpa only [taylor_apply, C_1, add_comm X (1 : Polynomial ℚ)] using
    (natDegree_taylor (Polynomial.bernoulli n) (1 : ℚ)).trans (bernoulli_natDegree_eq n)

private theorem translated_top (n : ℕ) :
    ((Polynomial.bernoulli n).comp (1 + X)).coeff n = 1 := by
  have h := coeff_taylor_natDegree (1 : ℚ) (Polynomial.bernoulli n)
  rw [← coeff_natDegree, bernoulli_natDegree_eq] at h
  simpa [taylor_apply, add_comm X (1 : Polynomial ℚ), coeff_bernoulli] using h

private theorem shifted_power_degree (m : ℕ) : ((1 + X : Polynomial ℚ)^m).natDegree = m := by
  simpa only [C_1, add_comm X (1 : Polynomial ℚ)] using
    (natDegree_pow_X_add_C m (1 : ℚ))

theorem row_degree_le (i : ℕ) : (row i).natDegree ≤ i := by
  cases i with
  | zero => simp [row]
  | succ m =>
    change (difference m).natDegree ≤ m+1
    unfold difference
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_C_mul_le _ _).trans
      exact (natDegree_sub_le _ _).trans (max_le (translated_degree _).le (by simp))
    · rw [shifted_power_degree]
      omega

theorem row_succ_diagonal (m : ℕ) : (row (m+1)).coeff (m+1) = (m+1 : ℚ)⁻¹ := by
  have hz : ((1 + X : Polynomial ℚ)^m).coeff (m+1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [shifted_power_degree]; omega)
  simp [row, difference, coeff_sub, coeff_C_mul, hz, translated_top]

theorem row_diagonal_ne_zero (i : ℕ) : (row i).coeff i ≠ 0 := by
  cases i with
  | zero => simp [row]
  | succ m =>
    rw [row_succ_diagonal]
    positivity

theorem row_degree_eq (i : ℕ) : (row i).natDegree = i :=
  natDegree_eq_of_le_of_coeff_ne_zero (row_degree_le i) (row_diagonal_ne_zero i)

theorem coefficientMatrix_det_ne_zero (N : ℕ) : (coefficientMatrix N).det ≠ 0 := by
  have htri : (coefficientMatrix N).IsLowerTriangular := by
    intro i j hij
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (row_degree_le i.val) hij)
  rw [Matrix.det_of_isLowerTriangular _ htri]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => row_diagonal_ne_zero i.val)

theorem inverse_column_of_rows
    (H : ∀ i, (row i).sum (fun j a => a * sequence j) = if i=1 then 1 else 0)
    (N : ℕ) (i : Fin (N+2)) : ((coefficientMatrix N)⁻¹) i 1 = sequence i.val := by
  let c : Fin (N+2) → ℚ := fun j => sequence j.val
  have hc : coefficientMatrix N *ᵥ c = Pi.single (1 : Fin (N+2)) 1 := by
    funext j
    change (∑ k : Fin (N+2), (row j.val).coeff k.val * sequence k.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun k => (row j.val).coeff k * sequence k)]
    rw [← (row j.val).sum_over_range' (f := fun k a => a * sequence k)
      (by simp) (N+2) (lt_of_le_of_lt (row_degree_le j.val) j.isLt), H]
    by_cases h : j = 1
    · subst j
      simp
    · have hval : j.val ≠ 1 := fun w => h (Fin.ext (by simpa using w))
      simp [h, hval]
  have hmul := congrArg (fun v => (coefficientMatrix N)⁻¹ *ᵥ v) hc
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (coefficientMatrix_det_ne_zero N)), Matrix.one_mulVec, Matrix.mulVec_single_one] at hmul
  exact congrFun hmul.symm i

theorem abs_inverse_column_of_rows
    (H : ∀ i, (row i).sum (fun j a => a * sequence j) = if i=1 then 1 else 0)
    (hnonneg : ∀ j, 0 ≤ sequence j) (N : ℕ) (i : Fin (N+2)) :
    |((coefficientMatrix N)⁻¹) i 1| = sequence i.val := by
  rw [inverse_column_of_rows H, abs_of_nonneg (hnonneg _)]

end A089677

namespace A089677

open Polynomial OMA.S_oeis_a089677

theorem functional_difference (m : ℕ) : Phi (difference m) = 0 := by
  rw [difference_as_shift, Phi_sub, Phi_add, Phi_comp, powerSum_zero]
  ring

theorem functional_row (i : ℕ) : phi (row i) = if i=1 then 1 else 0 := by
  cases i with
  | zero => simpa [row] using phi_one_zero
  | succ m =>
    change phi (difference m) = _
    rw [phi_eq, functional_difference, difference_at_neg_one]
    cases m <;> simp

end A089677

theorem OMA.solution : type_of% @OMA.S_oeis_a089677.main :=
  A089677.abs_inverse_column_of_rows A089677.functional_row A089677.sequence_nonneg
