import Proofs.Matrix.MatrixTraceSubmoduleEq20

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_5183.S
open Matrix Complex aux_sym_6671.L aux_sym_6671.LT.M
open W (aux_sym_816 aux_sym_1372 auxDef_2239 aux_sym_11009)
open aux_sym_10278 (aux_sym_9701 aux_sym_4416 AuxNs4985)
open LT.A (aux_sym_5908 aux_sym_360)
open Top.U (aux_sym_10744 aux_sym_3042)
variable {D : AuxStruct54} {J : aux_sym_3583 D.n ℝ} {E : aux_sym_6424} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : aux_sym_5908 → ι → ℤ}
  {𝔪 : Submodule ℂ (aux_sym_9930 ι)} {ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ}
  {z : aux_sym_5046 m ℝ} {n : aux_sym_5908 → ℤ} {K : AuxStruct41 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : aux_sym_5908 → aux_sym_9930 ι} {c : aux_sym_5046 m ℂ}

theorem eq_of_finset_lem_294 (U : Finset ι) : aux_decl_188 Uᶜ = 1 - aux_decl_188 U := by
  rw [aux_decl_188, aux_decl_188, ← diagonal_one, diagonal_sub]; congr; funext p; by_cases d : p ∈ U <;> simp [d]
theorem card_eq_of_finset_lem_21 (U : Finset ι) : (aux_decl_188 U).rank = U.card := by
  classical
  rw [aux_decl_188, rank_diagonal]; simp
theorem aux_eq_lem_16289 (σ : aux_sym_5908) (Y : aux_sym_9930 ι) : (aux_decl_170 σ Y).rank = Y.rank := aux_eq_lem_2247 σ.toRingHom Y
theorem aux_decl_55 (k : AuxStruct224 J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {G G' : aux_sym_9930 ι} (i : G * G' = 1) {U : Finset ι} {t e} {g : aux_sym_5046 D.n ℝ}
    {A : aux_sym_5046 m ℝ} (b : ∀ x, ρ (aux_sym_9701 t *ᵥ x) * (G * aux_sym_5955 U * G') = G * aux_sym_5955 U * G' * ρ x) (r : aux_sym_10910 β (G * aux_decl_188 U * G') e)
    (o : g * aux_sym_1372 t = aux_sym_1372 t * g ∧ IsUnit A ∧ A * aux_sym_1372 a = aux_sym_1372 a * A ∧ ∀ j, A * aux_sym_1372 (ϱ j) = (∑ l, g l j • aux_sym_1372 (ϱ l)) * A) :
    ∃ X X', Q β X (aux_sym_267 A) ∧ Q β X' (aux_sym_267 A⁻¹) ∧ ∀ σ, X' σ * X σ = 1 ∧ ∃ V, (V = U ∨ (V = Uᶜ ∧ V.card = U.card)) ∧
      X σ * aux_decl_170 σ (G * aux_decl_188 U * G') = aux_decl_170 σ (G * aux_decl_188 V * G') * X σ ∧ aux_decl_170 σ (G * aux_decl_188 U * G') * X' σ = X' σ * aux_decl_170 σ (G * aux_decl_188 V * G') := by
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩ := o
  have i' := mul_eq_one_comm.1 i
  have u := congrArg aux_sym_267 (nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 aux_sym_6212))
  replace aux_sym_9003 := congrArg aux_sym_267 aux_sym_9003
  replace aux_sym_2337 := congrArg aux_sym_267 aux_sym_2337
  simp only [map_mul, map_one, aux_eq_lem_13068] at u aux_sym_9003 aux_sym_2337
  have u' := mul_eq_one_comm.1 u
  have v : ∀ x, aux_sym_267 A * aux_sym_4416 ϱ x = aux_sym_4416 ϱ (aux_sym_267 g *ᵥ x) * aux_sym_267 A := fun x => by
    have := fun j => congrArg aux_sym_267 (aux_sym_4882 j)
    simp only [map_mul, aux_eq_lem_13068, sum_lem_71 fun l => g l _] at this
    simp only [aux_sym_4416, Finset.mul_sum, mul_smul_comm, this, ← smul_mul_assoc, ← Finset.sum_mul, Finset.smul_sum, smul_smul, mulVec,
      dotProduct, Finset.sum_smul, mul_comm (x _)]
    rw [Finset.sum_comm]; rfl
  generalize aux_sym_267 A⁻¹ = B', aux_sym_267 A = B at u u' v aux_sym_2337
  obtain ⟨X, q⟩ := k.aux_sym_8218 aux_sym_2337
  obtain ⟨X', q'⟩ := k.aux_sym_8218 (c := B') (by linear_combination (norm := noncomm_ring) u * aux_sym_9701 a * B' - B' * aux_sym_9701 a * u' - B' * aux_sym_2337 * B')
  have w : G * aux_sym_5955 U * G' = 1 - (G * aux_decl_188 U * G' + G * aux_decl_188 U * G') := by 
    rw [aux_eq_lem_12271, mul_sub, sub_mul, mul_one, i, mul_add, add_mul]
  have pp : ∀ σ, aux_decl_170 σ (G * aux_decl_188 U * G') * aux_decl_170 σ (G * aux_decl_188 U * G') = aux_decl_170 σ (G * aux_decl_188 U * G') := fun σ => by
    rw [← map_mul, mul_assoc, ← mul_assoc G', ← mul_assoc G', i', one_mul, ← mul_assoc, mul_assoc G, eq_of_finset_lem_339]
  have aux_sym_8398 : Q β (fun σ => aux_decl_170 σ (G * aux_decl_188 U * G')) (aux_sym_9701 e) := Q.aux_sym_138 r
  have aux_sym_626 := Q.aux_sym_62.aux_sym_60 (aux_sym_8398.add aux_sym_8398)
  have t2 := k.f.ext (aux_sym_626.mul aux_sym_626) .aux_sym_62 fun σ => by linear_combination (norm := noncomm_ring) pp σ + pp σ + pp σ + pp σ
  have aux_sym_4382 := fun x => k.f.ext ((k.aux_sym_4062 (aux_sym_9701 t *ᵥ x)).mul aux_sym_626) (aux_sym_626.mul (k.aux_sym_4062 x)) fun σ => by
    have := congrArg (aux_decl_170 σ) (b (σ.symm ∘ x))
    rwa [w, map_mul, map_mul, map_sub, map_add, map_one, ← eq_of_matrix_lem_363] at this
  generalize 1 - (aux_sym_9701 e + aux_sym_9701 e) = T at aux_sym_626 t2 aux_sym_4382
  refine ⟨X, X', q, q', fun σ => ?_⟩
  have y := k.f.inj (q'.mul q) .aux_sym_62 u σ
  obtain ⟨l, hl⟩ := k.aux_sym_5608 (((aux_sym_626.mul q').mul aux_sym_626).mul q) (fun x => by
    have := aux_sym_4382 (aux_sym_267 g *ᵥ x)
    rw [mulVec_mulVec, ← aux_sym_9003, ← mulVec_mulVec] at this
    have s : B' * aux_sym_4416 ϱ (aux_sym_267 g *ᵥ aux_sym_9701 t *ᵥ x) = aux_sym_4416 ϱ (aux_sym_9701 t *ᵥ x) * B' := by
      linear_combination (norm := noncomm_ring) u * aux_sym_4416 ϱ (aux_sym_9701 t *ᵥ x) * B' - B' * aux_sym_4416 ϱ (aux_sym_267 g *ᵥ aux_sym_9701 t *ᵥ x) * u' - B' * v _ * B'
    have s' : T * aux_sym_4416 ϱ (aux_sym_9701 t *ᵥ x) = aux_sym_4416 ϱ x * T := by
      linear_combination (norm := noncomm_ring) T * aux_sym_4382 x * T + t2 * aux_sym_4416 ϱ x * T - T * aux_sym_4416 ϱ (aux_sym_9701 t *ᵥ x) * t2
    linear_combination (norm := noncomm_ring) T * B' * T * v x - T * B' * this * B + T * s * T * B + s' * B' * T * B) σ
  obtain ⟨P, rfl | rfl, p1, p2⟩ := pm (pp σ) y hl
  · exact ⟨y, U, .inl rfl, p2⟩
  have s : aux_decl_170 σ (G * aux_decl_188 Uᶜ * G') = 1 - aux_decl_170 σ (G * aux_decl_188 U * G') := by rw [eq_of_finset_lem_294, mul_sub, sub_mul, mul_one, i, map_sub, map_one]
  have d : ∀ V : Finset ι, (aux_decl_170 σ (G * aux_decl_188 V * G')).trace = V.card := fun V => by
    rw [trace_eq_lem_85, trace_mul_cycle, i', one_mul]; simp [aux_decl_188]
  rw [← s] at p1 p2
  exact ⟨y, Uᶜ, .inr ⟨rfl, Nat.cast_injective (R := ℂ) (by rw [← d, ← d, p1])⟩, p2⟩
theorem gen : aux_sym_8992 := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M U G G' t e o cr aux_sym_2105 A1 aux_sym_6612 r1 => by
  classical
  obtain ⟨K, γ, α, δ, k⟩ := aux_decl_203 M
  have cm := M.aux_sym_8374.1.mem.2.1
  have := cm.1
  have := aux_nonempty_lem_105 M.aux_sym_8374.1
  have i := o.inv.1
  have aux_sym_3888 : ∀ {Y Y' : aux_sym_9930 ι}, Y * Y' = 1 → Y.det ≠ 0 ∧ Y'.det ≠ 0 := fun e =>
    mul_ne_zero_iff.1 (by rw [← det_mul, e, det_one]; exact one_ne_zero)
  replace aux_sym_6612 : aux_sym_10910 β (1 * aux_decl_188 (U 0) * 1) (e 0) := by rwa [one_mul, mul_one]
  replace r1 : aux_sym_10910 β (G * aux_decl_188 (U 1) * G') (e 1) := by
    rw [aux_sym_10910, Matrix.mul_assoc, Matrix.mul_assoc, ← r1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
  have q0 : Q β (fun σ => aux_decl_170 σ (1 * aux_decl_188 (U 0) * 1)) (aux_sym_9701 (e 0)) := Q.aux_sym_138 aux_sym_6612
  have aux_sym_1323 : Q β (fun σ => aux_decl_170 σ (G * aux_decl_188 (U 1) * G')) (aux_sym_9701 (e 1)) := Q.aux_sym_138 r1
  have c : ∀ σ V₀ V₁, (V₀ = U 0 ∨ (V₀ = (U 0)ᶜ ∧ V₀.card = (U 0).card)) → (V₁ = U 1 ∨ (V₁ = (U 1)ᶜ ∧ V₁.card = (U 1).card)) →
      (aux_decl_170 σ (1 * aux_decl_188 (U 0) * 1)).rank ≤ (aux_decl_170 σ (G * aux_decl_188 V₁ * G') * aux_decl_170 σ (1 * aux_decl_188 V₀ * 1)).rank + 1 := fun σ V₀ V₁ u v => by
    rw [← map_mul, aux_eq_lem_16289, aux_eq_lem_16289, one_mul, one_mul, mul_one, mul_one, card_eq_of_finset_lem_21, mul_assoc G, mul_assoc G,
      rank_mul_eq_right_of_det_ne_zero _ _ (aux_sym_3888 i).1]
    exact cr.2 ![V₀, V₁] (Fin.forall_fin_two.2 ⟨u, v⟩)
  have aux_sym_816 : ∀ c : aux_sym_5046 m ℚ, c.rank = (aux_sym_9701 c).rank := fun c => (aux_eq_lem_2247 (Rat.castHom ℂ) c).symm
  have rr : ∀ c : aux_sym_5046 m ℝ, c.rank = (aux_sym_267 c).rank := fun c => (aux_eq_lem_2247 ofRealHom c).symm
  obtain ⟨p, (qp : Q β _ (aux_sym_267 p))⟩ := k.f.matrix_exists_lem_2 (X := fun σ => (if aux_sym_360 E σ (.refl ℂ) then 1 else 0 : ℂ) • 1) (fun σ τ d => by
    simp only [show aux_sym_360 E σ (.refl ℂ) ↔ aux_sym_360 E τ (.refl ℂ) from forall₃_congr fun x u _ => by rw [d x u]]) fun σ => by
    simp only [show aux_sym_360 E (aux_sym_2528 σ) (.refl ℂ) ↔ aux_sym_360 E σ (.refl ℂ) from forall₃_congr fun x u v => by
      rw [show aux_sym_2528 σ x = σ x from (cm.2.2 σ x u).2.symm.trans (congrArg σ v)], eq_of_complex_lem_403, apply_ite star, star_one, star_zero]
  obtain ⟨f, hf⟩ := k.f.aux_decl_80 k.pr k.aux_sym_4055 qp fun t => ⟨_, rfl⟩
  refine ⟨⟨?_, ?_⟩, p, aux_decl_209 (p := f) (hf.trans (congrArg (f.aeval ·) (aux_eq_lem_13068 a).symm)), fun d => ?_, aux_lem_7522 ((map_mul aux_sym_267 _ _).trans
    (k.f.ext (qp.mul qp) qp fun σ => by split_ifs <;> simp)), fun g A b => ?_⟩
  · simp only [aux_sym_816, k.f.aux_decl_128 q0, k.f.aux_decl_128 aux_sym_1323, aux_eq_lem_16289, one_mul, mul_one, rank_mul_eq_left_of_det_ne_zero _ _ (aux_sym_3888 i).2,
      rank_mul_eq_right_of_det_ne_zero _ _ (aux_sym_3888 i).1, card_eq_of_finset_lem_21, cr.1]
  · rw [aux_sym_816, aux_sym_816, aux_eq_lem_11993, k.f.aux_decl_128 q0, k.f.aux_decl_128 (aux_sym_1323.mul q0)]
    refine (Finset.sum_le_sum fun t _ => c _ _ _ (.inl rfl) (.inl rfl)).trans ?_
    rw [Finset.sum_add_distrib]
    simpa using (k.f.aux_lem_22144 k.al.1 k.pr k.aux_sym_4055).2
  · simpa [aux_sym_360] using k.f.inj qp .aux_sym_256 (d ▸ map_zero aux_sym_267) (.refl ℂ)
  obtain ⟨aux_sym_2679, h_step_22901, a0, -, aux_sym_3389⟩ := aux_decl_55 k (mul_one 1) (fun x => by rw [one_mul, mul_one]; exact aux_sym_2105 x) aux_sym_6612 (b 0).2
  obtain ⟨aux_sym_8729, h_step_38938, -, a1, aux_sym_8407⟩ := aux_decl_55 k i (fun x => by
    have : G' * (ρ (aux_sym_9701 (t 1) *ᵥ x) * G) * aux_sym_5955 (U 1) = aux_sym_5955 (U 1) * (G' * (ρ x * G)) := A1 x
    linear_combination (norm := noncomm_ring) G * this * G' - i * ρ (aux_sym_9701 (t 1) *ᵥ x) * G * aux_sym_5955 (U 1) * G' +
      G * aux_sym_5955 (U 1) * G' * ρ x * i) r1 (b 1).2
  obtain ⟨t₀, u₀⟩ := K.aux_sym_5928 (.refl ℂ)
  obtain ⟨t₁, u₁⟩ := K.aux_sym_5928 starRingAut
  simp only [rr, map_mul, aux_eq_lem_13068]
  rw [k.f.aux_decl_128 (q0.mul qp), k.f.aux_decl_128 ((((aux_sym_1323.mul a1).mul a0).mul q0).mul qp)]
  refine (Finset.sum_le_sum (g := fun t => _ + if aux_sym_360 E (K.s t) (.refl ℂ) then 1 else 0) fun t _ => ?_).trans
    (Finset.sum_add_distrib.le.trans (Nat.add_le_add_left ?_ _))
  · split_ifs
    · obtain ⟨aux_sym_3129, V₀, v0, aux_sym_6643, -⟩ := aux_sym_3389 (K.s t)
      obtain ⟨aux_sym_2778, V₁, v1, -, aux_sym_3055⟩ := aux_sym_8407 (K.s t)
      rw [one_smul, mul_one (aux_decl_170 _ _), mul_one (_ * aux_decl_170 _ _), aux_sym_3055, mul_assoc _ (aux_sym_2679 _), aux_sym_6643, ← mul_assoc _ _ (aux_sym_2679 _),
        rank_mul_eq_left_of_det_ne_zero _ _ (aux_sym_3888 aux_sym_3129).2, mul_assoc (h_step_38938 _), rank_mul_eq_right_of_det_ne_zero _ _ (aux_sym_3888 aux_sym_2778).1]
      exact c _ _ _ v0 v1
    · simp
  · rw [← Finset.card_filter]
    refine (Finset.card_le_card fun t d => ?_).trans (Finset.card_le_two (a := t₀) (b := t₁))
    exact Finset.mem_insert.2 (((Finset.mem_filter.1 d).2.symm.aux_sym_105 cm).imp (fun y => AuxStruct41.aux_sym_1952 fun x v => (y x v).trans (u₀ x v))
      fun y => Finset.mem_singleton.2 (AuxStruct41.aux_sym_1952 fun x v => (y x v).trans (u₁ x v)))
end aux_sym_6671.aux_sym_5183.S
