import Proofs.Valuation.ValuationPolyMatrixMem2
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomLe
import Proofs.Derivation.DerivationMatrixIdeal3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix Polynomial aux_sym_5566
open AuxNs2424 (AuxNs6111)
section
variable {n : ℕ} {Lt : MatrixSumStruct n} {F : Type} [Field F] [CharZero F]
variable {l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {Λ : aux_sym_5566.AuxStruct24 l} {μ ν ρ : Fin l → ℤ} {O : ValuationSubring F} {ϖ : Fˣ} {g : aux_sym_5046 n F}
end
def auxDef_9568 : Prop := AuxNs6407 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 2)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => ∀ x b j : aux_sym_5046 e.s.N e.K, x ∈ G e.H ⊤ ⊤ → x.map e.σ = x → b.map e.σ = b → j.map e.σ = j →
  Commute b x → Commute j x → e.aux_sym_7894 ⊤ e.μ b 1 → j ∈ G e.H ⊤ e.W.toSubring → ¬ aux_sym_8373 x → ∃ h : ℕ → aux_sym_5046 e.s.N e.K, ∀ i,
    (h i).map e.σ = h i ∧ e.aux_sym_7894 ⊤ e.μ b (h i) ∧ e.AuxNs4741 (h i) (j * h i) ∧
    ∀ i', i < i' → ∀ g ∈ G e.H ⊤ ⊤, g.map e.σ = g → Commute g x → ¬ e.AuxNs4741 (h i) (g * h i')
theorem aux_lem_12017 (aux_sym_7314 : auxDef_6781) : auxDef_9568 := fun s => by
  obtain ⟨c, c0, aux_sym_9587⟩ := s.hH.1.aux_le_lem_2507
  refine ⟨c, c0, fun p e aux_sym_4847 hc x b j x1 aux_sym_9368 aux_sym_6691 aux_sym_4350 aux_sym_5404 aux_sym_725 aux_sym_7898 aux_sym_7167 aux_sym_1793 => ?_⟩
  subst aux_sym_4847
  have σ := e.hH.1
  have aux_sym_3308 := (aux_sym_7314.2 p e).1
  have hϖ : e.ϖ.1 ∈ e.W.toSubring := aux_sym_3308.2.1
  let F := RingHom.eqLocusField e.σ.toRingHom (RingHom.id _)
  have up : ∀ y : aux_sym_5046 e.s.N e.K, y.map e.σ = y → ∃ y₀ : aux_sym_5046 e.s.N F, y = y₀.map F.subtype := fun y h =>
    ⟨.of fun i j => ⟨y i j, congrFun (congrFun h i) j⟩, rfl⟩
  have cm : ∀ {y y' : aux_sym_5046 e.s.N F}, Commute (y.map F.subtype) (y'.map F.subtype) → Commute y y' := fun h =>
    Matrix.map_injective F.subtype.injective (Matrix.map_mul.trans (h.eq.trans Matrix.map_mul.symm))
  have u : e.v.ν (c.factorial : ℂ)⁻¹ ≤ 1 := by
    rw [map_inv₀, e.aux_sym_344 (e.v.hp.1.coprime_iff_not_dvd.2 (mt e.v.hp.1.dvd_factorial.1 hc.not_ge)).symm, inv_one]
  obtain ⟨γ, δ⟩ := aux_sym_9587 c le_rfl _ (aux_lem_18091 e.W.toSubring c.factorial_ne_zero ((e.aux_sym_3482 _).2 u))
  obtain ⟨x, rfl⟩ := up x aux_sym_9368
  obtain ⟨k₀, aux_sym_5270, ν, z, z0, p1, p2, aux_sym_838⟩ := aux_ne_zero_lem_29 (O := e.W.comap F.subtype) (aux_sym_9587 c le_rfl _ (aux_lem_18091
    (e.W.comap F.subtype).toSubring c.factorial_ne_zero
    ((e.aux_sym_3482 _).2 u))).2 (of_ring_hom_lem_149 _ ((aux_sym_10533 σ _).aux_lem_22736 x1)) (mt (aux_sym_8373.map _) aux_sym_1793)
  have aux_sym_5336 : k₀.map F.subtype ∈ G e.H ⊤ e.W.toSubring := mem_of_ring_hom_lem_11 two_ne_zero.isUnit _ (fun _ h => h) aux_sym_5270
  have aux_sym_5555 : (k₀.map F.subtype).map e.σ = k₀.map F.subtype := Matrix.ext fun i j => (k₀ i j).2
  have aux_sym_1323 : ∀ (i : ℕ) y, y.map e.σ = y → Commute y (x.map F.subtype) →
      AuxNs6441 e.H ((i : ℤ) • ν) (k₀.map F.subtype * y * (k₀.map F.subtype)⁻¹) := fun i y a b => by
    obtain ⟨y, rfl⟩ := up y a
    rw [← map_inv' (of_subring_lem_10 σ aux_sym_5270), ← Matrix.map_mul, ← Matrix.map_mul]
    refine fun a a' f => (p1 y (cm b)).map _ a a' ?_
    rw [dotProduct_smul, dotProduct_smul] at f
    exact lt_of_mul_lt_mul_left f i.cast_nonneg
  have aux_sym_1492 : ∀ i, (k₀.map F.subtype *ᵥ F.subtype ∘ z) i ≠ 0 → 0 < e.H.wt i ⬝ᵥ ν := fun i a => p2 i fun f => a
    ((RingHom.map_mulVec _ _ _ i).symm.trans (by rw [f, map_zero]))
  generalize k₀.map F.subtype = k at aux_sym_5336 aux_sym_5555 aux_sym_1323 aux_sym_1492
  obtain ⟨i0, aux_sym_7635, aux_sym_4725⟩ := aux_lem_26682 σ aux_sym_5336
  have aux_sym_1850 : ∀ ν, k⁻¹ * e.H.aux_sym_9569 (-ν) e.ϖ * (e.H.aux_sym_9569 ν e.ϖ * k) = 1 := fun ν => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k, aux_eq_lem_9752, Matrix.one_mul, aux_sym_4725]
  have hσ : ∀ ν, (k⁻¹ * e.H.aux_sym_9569 ν e.ϖ).map e.σ = k⁻¹ * e.H.aux_sym_9569 ν e.ϖ := fun ν => Matrix.map_mul.trans (congrArg₂ _
    ((map_inv' (of_subring_lem_10 σ aux_sym_5336) e.σ.toRingHom).trans (congrArg _ aux_sym_5555)) ((aux_sym_10593 e.σ.toRingHom ν e.ϖ).trans
      (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))))
  refine ⟨fun i => k⁻¹ * e.H.aux_sym_9569 (-((i : ℤ) • ν)) e.ϖ, fun i => ⟨hσ _, ⟨mul_mem (aux_lem_22657 le_rfl le_top i0) (aux_lem_7219 (aux_sym_10.subring_mem_lem_12 _ _)), ?_⟩,
    ⟨_, aux_sym_9896 δ hϖ (mul_mem (mul_mem aux_sym_5336 aux_sym_7167) i0) (aux_sym_1323 i j aux_sym_4350 aux_sym_725), ?_⟩, fun i' lt g g1 g2 aux_sym_8244 ⟨r, r1, r2⟩ => z0 ?_⟩⟩
  · obtain ⟨-, a, a1, a', a2, f⟩ := aux_sym_7898
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at f
    have := aux_lem_24932 (μ := e.μ) γ δ aux_sym_3308 (fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
      ⟨_, mul_mem aux_sym_5336 a1, _, mul_mem a2 i0, by rw [f]; simp only [Matrix.mul_assoc]⟩ (aux_sym_1323 i b aux_sym_6691 aux_sym_5404)
    rw [hσ, inv_eq_right_inv (aux_sym_1850 _)]
    simpa only [Matrix.mul_assoc] using this
  · rw [← Matrix.one_mul (j * _), ← aux_sym_1850 ((i : ℤ) • ν)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, rfl⟩ := up g g2
    have h1 : g.map F.subtype *ᵥ F.subtype ∘ z = F.subtype ∘ z := funext fun a => (RingHom.map_mulVec _ _ _ a).symm.trans
      (by rw [aux_sym_838 g (of_ring_hom_lem_149 _ ((aux_sym_10533 σ _).aux_lem_22736 g1)) (cm aux_sym_8244)]; rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    let d : Fin e.s.N → e.K := fun a => if 0 < e.H.wt a ⬝ᵥ ν then (e.ϖ ^ ((m + 1) * e.H.wt a ⬝ᵥ ν)).1 else 0
    have h2 : diagonal d *ᵥ (e.H.aux_sym_9569 ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z =
        (e.H.aux_sym_9569 (((i + m + 1 : ℕ) : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z := funext fun a => by
      simp only [← mulVec_mulVec, aux_sym_7836.AuxNs4060.aux_sym_9569, mulVec_diagonal, d]
      split_ifs with f
      · rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, dotProduct_smul, dotProduct_smul]
        congr 3
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [not_not.1 (mt (aux_sym_1492 a) f), mul_zero, mul_zero, mul_zero]
    have h3 := Loc.S.aux_sym_35 (Loc.S.mul (aux_mem_lem_2079 δ.two r1) (g' := diagonal d) fun a a' => by
      rw [diagonal_apply]
      simp only [d]
      split_ifs with f f'
      · rw [Units.val_zpow_eq_zpow_val, e.hϖ]
        refine lt_of_eq_of_lt (congrArg e.v.ν (map_zpow₀ e.K.subtype _ _)) ?_
        rw [map_zpow₀, map_natCast]
        exact zpow_lt_one₀ (e.v.ν.pos (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)) (e.aux_sym_117.1 e.w.lt) (by positivity)
      all_goals simp) (w := (e.H.aux_sym_9569 ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z) (by
      rw [← mulVec_mulVec, h2, mulVec_mulVec, ← Matrix.one_mul r, ← mul_eq_one_comm.1 (aux_sym_1850 ((i : ℤ) • ν)), Matrix.mul_assoc _ _ r,
        ← r2, Matrix.mul_assoc, Matrix.mul_assoc (g.map _), aux_sym_1850, Matrix.mul_one, ← mulVec_mulVec, h1])
    suffices F.subtype ∘ z = 0 from funext fun a => F.subtype.injective (congrFun this a)
    rw [← one_mulVec (_ ∘ z), ← aux_sym_1850 ((i : ℤ) • ν), ← mulVec_mulVec, h3, mulVec_zero]
end aux_sym_6671.aux_sym_4504
