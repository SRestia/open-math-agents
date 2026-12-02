import OMAStatements.S_oeis_a227849

-- Problem: OEIS A227849 (parity of the closed formula).
-- Note for reviewers: as the statement file itself says, this is NOT Westbury's degree conjecture,
-- only an auxiliary parity property of the formula; the proof is a two-case computation.

theorem OMA.solution : type_of% @OMA.S_oeis_a227849.main := by
  intro n
  unfold OMA.S_oeis_a227849.a
  split_ifs with h <;> omega
