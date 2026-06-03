namespace RH

/-
  Formal skeleton of the global contradiction.

  Notation follows the paper:
  Phi      : boundary-to-logarithmic internalization
  P        : passage map to interior cohomology
  Phihat   : P ∘ Phi
  ctilde   : interior class Phihat gamma
  Tpartial : boundary Hecke/Satake action
  Tbang    : interior Hecke action
  lam      : Satake/Hecke eigenvalue
-/

theorem no_offline_zeta_zero
    (ZeroPoint GoodPrime Scalar Hbd Hlog Hint : Type)
    (BNonzero : Hbd -> Prop)
    (INonzero : Hint -> Prop)
    (ZetaZero : ZeroPoint -> Prop)
    (OffLine : ZeroPoint -> Prop)
    (RankinSelbergZero : ZeroPoint -> Prop)
    (AbsGT2 : Scalar -> Prop)

    (gamma : ZeroPoint -> Hbd)
    (Phi : Hbd -> Hlog)
    (P : Hlog -> Hint)
    (ctilde : ZeroPoint -> Hint)

    (Tpartial : GoodPrime -> Hbd -> Hbd)
    (Tbang : GoodPrime -> Hint -> Hint)
    (lam : ZeroPoint -> GoodPrime -> Scalar)

    (smulHbd : Scalar -> Hbd -> Hbd)
    (smulHint : Scalar -> Hint -> Hint)

    (zero_lifting :
      forall rho : ZeroPoint,
        ZetaZero rho ->
        RankinSelbergZero rho)

    (boundary_class_nonzero :
      forall rho : ZeroPoint,
        RankinSelbergZero rho ->
        BNonzero (gamma rho))

    (interior_transfer_nonzero :
      forall rho : ZeroPoint,
        BNonzero (gamma rho) ->
        INonzero (ctilde rho))

    (ctilde_def :
      forall rho : ZeroPoint,
        ctilde rho = P (Phi (gamma rho)))

    (Phihat_smul :
      forall (a : Scalar) (x : Hbd),
        P (Phi (smulHbd a x)) =
        smulHint a (P (Phi x)))

    (boundary_satake_eigen :
      forall (rho : ZeroPoint) (ell : GoodPrime),
        Tpartial ell (gamma rho) =
        smulHbd (lam rho ell) (gamma rho))

    (hecke_equivariance :
      forall (ell : GoodPrime) (x : Hbd),
        P (Phi (Tpartial ell x)) =
        Tbang ell (P (Phi x)))

    (large_good_prime :
      forall rho : ZeroPoint,
        OffLine rho ->
        exists ell : GoodPrime, AbsGT2 (lam rho ell))

    (deligne_bound :
      forall (ell : GoodPrime) (x : Hint) (a : Scalar),
        INonzero x ->
        Tbang ell x = smulHint a x ->
        Not (AbsGT2 a))

    (rho : ZeroPoint)
    (hz : ZetaZero rho)
    (hoff : OffLine rho) :
    False := by

  have hRS : RankinSelbergZero rho :=
    zero_lifting rho hz

  have hgamma : BNonzero (gamma rho) :=
    boundary_class_nonzero rho hRS

  have hctilde : INonzero (ctilde rho) :=
    interior_transfer_nonzero rho hgamma

  cases large_good_prime rho hoff with
  | intro ell hgt =>

    have h1 :
        Tbang ell (ctilde rho) =
        Tbang ell (P (Phi (gamma rho))) := by
      exact congrArg (fun y => Tbang ell y) (ctilde_def rho)

    have h2 :
        Tbang ell (P (Phi (gamma rho))) =
        P (Phi (Tpartial ell (gamma rho))) := by
      exact (hecke_equivariance ell (gamma rho)).symm

    have h3 :
        P (Phi (Tpartial ell (gamma rho))) =
        P (Phi (smulHbd (lam rho ell) (gamma rho))) := by
      exact congrArg (fun y => P (Phi y)) (boundary_satake_eigen rho ell)

    have h4 :
        P (Phi (smulHbd (lam rho ell) (gamma rho))) =
        smulHint (lam rho ell) (P (Phi (gamma rho))) := by
      exact Phihat_smul (lam rho ell) (gamma rho)

    have h5 :
        smulHint (lam rho ell) (P (Phi (gamma rho))) =
        smulHint (lam rho ell) (ctilde rho) := by
      exact congrArg (fun y => smulHint (lam rho ell) y) (ctilde_def rho).symm

    have heig :
        Tbang ell (ctilde rho) =
        smulHint (lam rho ell) (ctilde rho) := by
      exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 (Eq.trans h4 h5)))

    exact (deligne_bound ell (ctilde rho) (lam rho ell) hctilde heig) hgt

end RH
