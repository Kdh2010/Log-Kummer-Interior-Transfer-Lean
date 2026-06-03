namespace RH

/-
  Passage-map detection.

  This file verifies the formal implication used in the paper:

      R_rho = r_rho ∘ P,
      R_rho c ≠ 0

  imply

      P c ≠ 0.
-/

theorem P_nonzero_of_factorized_detector
    (Hlog Hint Scalar : Type)
    (zeroHint : Hint)
    (zeroScalar : Scalar)
    (P : Hlog -> Hint)
    (R_rho : Hlog -> Scalar)
    (r_rho : Hint -> Scalar)
    (r_rho_zero :
      r_rho zeroHint = zeroScalar)
    (detector_factorization :
      forall x : Hlog,
        R_rho x = r_rho (P x))
    (c : Hlog)
    (hR :
      Not (R_rho c = zeroScalar)) :
    Not (P c = zeroHint) := by

  intro hP
  apply hR

  calc
    R_rho c = r_rho (P c) := by
      exact detector_factorization c
    _ = r_rho zeroHint := by
      rw [hP]
    _ = zeroScalar := by
      exact r_rho_zero

end RH
