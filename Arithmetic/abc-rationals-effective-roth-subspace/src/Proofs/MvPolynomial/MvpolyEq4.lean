import Proofs.MvPolynomial.MvpolyFinsetFinsuppIff
import Proofs.WittVector.WittDerivationMvpoly11

noncomputable section
namespace aux_sym_4781.AuxNs6255

variable {K : Type} [Field K]

theorem mvpoly_eq_lem_37 (p : ℕ) (u : mvpolyDef_105 K) :
    derivationMvpolyDef_3 p K u = MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) u -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ (p - 1) * MvPolynomial.pderiv ((1 : Fin 3),
        (1 : Fin 2)) u := by
  simp [derivationMvpolyDef_3]

private theorem aux_lem_7954 {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {u : mvpolyDef_105 K}
    {n : ℤ} (hu : u.IsWeightedHomogeneous (fun v => (aux_sym_9031 a p v : ℤ)) n) :
    (derivationMvpolyDef_3 p K u).IsWeightedHomogeneous (fun v => (aux_sym_9031 a p v : ℤ)) (n - a) := by
  have e0 : (aux_sym_9031 a p ((1 : Fin 3), (0 : Fin 2)) : ℤ) = a := by
    simp [aux_sym_9031, aux_sym_9140]
  have e1 : (aux_sym_9031 a p ((1 : Fin 3), (1 : Fin 2)) : ℤ) = p * a := by
    simp [aux_sym_9031, aux_sym_9140]
  have h0 := mvpoly_lem_265 hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := ((MvPolynomial.isWeightedHomogeneous_X K _ ((1 : Fin 3), (0 : Fin 2))).pow
    (p - 1)).mul (mvpoly_lem_265 hu ((1 : Fin 3), (1 : Fin 2)))
  rw [e0] at h0 h1
  rw [e1] at h1
  rw [mvpoly_eq_lem_37]
  refine of_mvpoly_lem_38 h0 ?_
  convert h1 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

private theorem aux_lem_9877 {p : ℕ} (hp : 1 ≤ p) (a : ℕ)
    {g u : mvpolyDef_105 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (aux_sym_9031 a p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (aux_sym_9031 a p v : ℤ)) e) (j : ℕ) :
    (auxDef_4118 (derivationMvpolyDef_3 p K) g u (j + 1)).IsWeightedHomogeneous
      (fun v => (aux_sym_9031 a p v : ℤ)) (e + j * eg - (j + 1) * a) := by
  induction j with
  | zero => simpa [auxDef_4118] using aux_lem_7954 hp a hu
  | succ j ih =>
    have h1 := hg.mul (aux_lem_7954 hp a ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C _ ((2 * j + 1 : ℕ) : K)).mul
      ((aux_lem_7954 hp a hg).mul ih)
    rw [map_natCast] at h2
    refine of_mvpoly_lem_38 ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem aux_lem_15600 {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g aux_sym_6643 u : mvpolyDef_105 K}
    {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (aux_sym_9031 a p v : ℤ)) eg)
    (hw : aux_sym_6643.IsWeightedHomogeneous (fun v => (aux_sym_9031 a p v : ℤ)) (eg + a))
    (hu : u.IsWeightedHomogeneous (fun v => (aux_sym_9031 a p v : ℤ)) e) :
    (aux_decl_743 p (derivationMvpolyDef_3 p K) g aux_sym_6643 u).IsWeightedHomogeneous (fun v => (aux_sym_9031 a p v : ℤ))
      (e + 2 * p * eg) := by
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ (sum_mem_of_mvpoly_finset_lem_13 _ _ ?_)
  · convert (hg.pow (2 * p)).mul hu using 1
    ring
  · intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by grind⟩
    have hk : 2 * (k + 1) ≤ 2 * p + 1 := by grind
    have h := ((((of_mvpoly_lem_134 hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C _ (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (aux_lem_9877 hp a hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    simp only [nsmul_eq_mul, Nat.cast_sub hk]
    push_cast
    ring

end aux_sym_4781.AuxNs6255
