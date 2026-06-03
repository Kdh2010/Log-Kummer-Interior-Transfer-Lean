namespace RH

/-
  Nonvanishing from a left inverse.

  This corresponds to the residue identity

      Res_beta ∘ Phi = id,

  which implies that a nonzero boundary class gamma cannot be sent to zero
  by Phi.
-/

theorem nonzero_of_left_inverse
    (Hbd Hlog : Type)
    (zeroHbd : Hbd)
    (zeroHlog : Hlog)

    (Phi : Hbd -> Hlog)
    (Res_beta : Hlog -> Hbd)

    (Res_beta_zero :
      Res_beta zeroHlog = zeroHbd)

    (residue_left_inverse :
      forall x : Hbd,
        Res_beta (Phi x) = x)

    (gamma : Hbd)
    (hgamma : Not (gamma = zeroHbd)) :
    Not (Phi gamma = zeroHlog) := by

  intro hPhi
  apply hgamma

  calc
    gamma = Res_beta (Phi gamma) := by
      exact (residue_left_inverse gamma).symm
    _ = Res_beta zeroHlog := by
      rw [hPhi]
    _ = zeroHbd := by
      exact Res_beta_zero

end RH
