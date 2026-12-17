import Proofs.Matrix.MatrixDetTrace35
import Proofs.Matrix.MatrixDetSubmoduleEq26
import Proofs.Matrix.MatrixDetTraceEq42

set_option autoImplicit false
namespace aux_sym_2281.MatrixDetNs47
open Matrix AuxNs383 AuxNs383.AuxNs4960 AuxNs383.aux_sym_5538 AuxNs383.Top Set
open aux_sym_9078 hiding aux_sym_223 auxDef_14139 aux_decl_20 dim aux_sym_3781 auxDef_1201 auxDef_7149 auxDef_13087 aux_sym_4531 AuxNs5216 AuxNs2025 aux_sym_8435
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → aux_sym_3628 g → aux_sym_3628 g} {j : G → aux_sym_3628 g → ℂ} {ν : aux_sym_3628 g → ℝ}

theorem aux_sym_94 (l1 : AuxNs382) (D : AuxStruct249 𝔥 a j ν) (γ : G) (𝔨 : Lie g) (le : 𝔨 ≤ 𝔥) : ∃ h_step_22272 ≤ 𝔥, a γ '' aux_sym_108 𝔨 = aux_sym_108 h_step_22272 := by
  obtain ⟨φ, ψ, h1, h3⟩ := D.rat γ
  have h2 : ∀ τ ∈ aux_sym_108 𝔥, ∀ Y, auxDef_6068 τ Y → auxDef_6068 (a γ τ) (ψ Y) := fun τ h Y c =>
    (((l1 g).1 _ ((D.mul τ h).2 γ).1.1).2.2.2.2 _).2 (by rw [h3 τ h, (((l1 g).1 τ h.1).2.2.2.2 Y).1 c])
  have mp : ∀ U V : Set (AuxNs196 g ℚ), U ⊆ 𝔥 → (∀ B, B ∈ V ↔ ∃ A : 𝔥, A.1 ∈ U ∧ (φ A).1 = B) →
      (submoduleDef_92 U).map ψ = submoduleDef_92 V := fun U V s h => by
    rw [submoduleDef_92, submoduleDef_92, Submodule.map_span]; congr 1; ext Y
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      exact ⟨_, (h _).2 ⟨⟨A, s hA⟩, hA, rfl⟩, (h1 ⟨A, s hA⟩).symm⟩
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨A, hA, rfl⟩ := (h B).1 hB
      exact ⟨_, ⟨A, hA, rfl⟩, h1 A⟩
  have mono : ∀ 𝔩 : Lie g, 𝔩 ≤ 𝔥 → submoduleDef_92 (𝔩 : Set (AuxNs196 g ℚ)) ≤ submoduleDef_92 𝔥 := fun 𝔩 h =>
    Submodule.span_mono (Set.image_mono h)
  let h_step_22272 : Lie g := ((𝔨.comap 𝔥.incl).map φ.toLieHom).map 𝔥.incl
  have le' : h_step_22272 ≤ 𝔥 := by rintro _ ⟨A, -, rfl⟩; exact A.2
  have m1 := mp 𝔨 h_step_22272 le fun B => ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩,
    by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩⟩
  have aux_sym_1112 := mp 𝔥 𝔥 subset_rfl fun B => ⟨fun h => ⟨φ.symm ⟨B, h⟩, (φ.symm ⟨B, h⟩).2, by simp⟩,
    by rintro ⟨A, -, rfl⟩; exact (φ A).2⟩
  have inj : Function.Injective (ψ.restrict (p := submoduleDef_92 𝔥) (q := submoduleDef_92 𝔥) fun Y h => aux_sym_1112.le ⟨Y, h, rfl⟩) :=
    LinearMap.injective_iff_surjective.2 fun Y => by
      obtain ⟨Z, aux_sym_5944, e⟩ := aux_sym_1112.ge Y.2
      exact ⟨⟨Z, aux_sym_5944⟩, Subtype.ext e⟩
  refine ⟨h_step_22272, le', Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨τ, ⟨hτ, Y, hY, c⟩, rfl⟩
    have m : τ ∈ aux_sym_108 𝔥 := ⟨hτ, Y, mono _ le hY, c⟩
    exact ⟨((D.mul τ m).2 γ).1.1, ψ Y, m1.le ⟨Y, hY, rfl⟩, h2 τ m Y c⟩
  · rintro τ ⟨hτ, Y, hY, c⟩
    obtain ⟨e1, e2⟩ := D.mul τ ⟨hτ, Y, mono _ le' hY, c⟩
    obtain ⟨m, aux_sym_7858⟩ := e2 γ⁻¹
    have e : a γ (a γ⁻¹ τ) = τ := by rw [← (aux_sym_7858 γ).1, mul_inv_cancel, e1]
    obtain ⟨Z, aux_sym_5944, rfl⟩ := m1.ge hY
    obtain ⟨Z', hZ', c'⟩ := m.2
    have c2 := h2 _ m Z' c'
    rw [e] at c2
    have u := ((l1 g).1 τ hτ).2.2.2.2
    have : (⟨Z', hZ'⟩ : submoduleDef_92 (𝔥 : Set (AuxNs196 g ℚ))) = ⟨Z, mono _ le aux_sym_5944⟩ :=
      inj (Subtype.ext (((u _).1 c2).trans ((u _).1 c).symm))
    obtain rfl : Z' = Z := congrArg Subtype.val this
    exact ⟨_, ⟨m.1, Z', aux_sym_5944, c'⟩, e⟩

theorem mem_of_complex_lem_10 (D : AuxStruct249 𝔥 a j ν) (γ : G) {f : aux_sym_3628 g → ℂ} (h : f ∈ aux_sym_4913 𝔥) : (fun τ => f (a γ τ)) ∈ aux_sym_4913 𝔥 := by
  obtain ⟨h1, C, n, h2⟩ := h
  obtain ⟨-, ψ, -, h3⟩ := D.rat γ
  obtain ⟨C', h4⟩ := AuxNs6120.aux_lem_12023 ψ
  refine ⟨DifferentiableOn.comp (f := fun (τ : Fin g → Fin g → ℂ) p q => a γ (Matrix.of τ) p q) h1
    (differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q => (D.aux_sym_5811 γ).2 p q) fun τ hτ => ((D.mul _ hτ).2 γ).1,
    |C| * C' ^ n, n, fun τ hτ => (h2 _ ((D.mul τ hτ).2 γ).1).trans ?_⟩
  have aux_sym_10106 : 0 ≤ aux_decl_268 (a γ τ) := add_nonneg zero_le_one (AuxNs6120.trace_le_lem_3 _)
  have h7 : aux_decl_268 (a γ τ) ≤ C' * aux_decl_268 τ := by rw [aux_decl_268, h3 τ hτ]; exact h4 _
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ aux_sym_10106 h7 n) (pow_nonneg aux_sym_10106 n) (abs_nonneg C)

theorem aux_lem_27367 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_6544 : F.AuxNs197) (q : F.subgroupComplexDef_8) : auxDef_6071 := by
  intro aux_sym_4706 aux_sym_5903 aux_sym_4494 g 𝔥 G _ a j ν d aux_sym_9054 τ hτ
  have am := fun γ x hx => ((d.mul x hx).2 γ).1
  have mu := fun δ γ x hx => (((d.mul x hx).2 γ).2 δ).1
  have aux_sym_7635 : ∀ γ, ∀ x ∈ aux_sym_108 𝔥, a γ⁻¹ (a γ x) = x := fun γ x h => by rw [← mu _ _ x h, inv_mul_cancel, (d.mul x h).1]
  have aux_sym_4725 : ∀ γ, ∀ x ∈ aux_sym_108 𝔥, a γ (a γ⁻¹ x) = x := fun γ x h => by rw [← mu _ _ x h, mul_inv_cancel, (d.mul x h).1]
  obtain ⟨d0, aux_sym_2967⟩ := aux_sym_5903 g 𝔥 τ ⟨hτ.1, d.sp, hτ.2.elim fun Y u => (((l1 g).1 τ hτ.1).2.2.2.2 Y).1 u.2 ▸ u.1⟩
  obtain ⟨G₁, f1, aux_sym_9307, up⟩ : ∃ G₁ : Subgroup G, G₁.FiniteIndex ∧ G₁.Normal ∧
      ∀ γ ∈ G₁, ∃ δ ∈ aux_sym_1148 𝔥, ∀ x ∈ aux_sym_108 𝔥, a γ x = aux_sym_47 δ.1 x :=
    d.up.elim fun G₀ ⟨_, u⟩ => ⟨G₀.normalCore, inferInstance, inferInstance, fun γ h => u γ (G₀.normalCore_le h)⟩
  have aux_sym_1850 : ∀ γ (δ : aux_sym_5458 g), (∀ x ∈ aux_sym_108 𝔥, a γ x = aux_sym_47 δ.1 x) → ∀ x ∈ aux_sym_108 𝔥, a γ⁻¹ x = aux_sym_47 (δ⁻¹).1 x :=
    fun γ δ h x hx => by rw [← aux_sym_3653 aux_sym_1247 δ (am γ⁻¹ x hx).1, ← h _ (am γ⁻¹ x hx), aux_sym_4725 γ x hx]
  have aux_sym_2765 : ∀ γ γ' (δ δ' : aux_sym_5458 g), (∀ x ∈ aux_sym_108 𝔥, a γ x = aux_sym_47 δ.1 x) → (∀ x ∈ aux_sym_108 𝔥, a γ' x = aux_sym_47 δ'.1 x) →
      ∀ x ∈ aux_sym_108 𝔥, a (γ * γ') x = aux_sym_47 (δ * δ').1 x := fun γ γ' δ δ' h h' x hx => by
    rw [mu _ _ x hx, aux_eq_lem_2185 aux_sym_1247 _ _ hx.1, h _ (am γ' x hx), h' x hx]
  let Γ : Subgroup (aux_sym_1148 𝔥) :=
    { carrier := {δ | ∃ γ ∈ G₁, ∀ x ∈ aux_sym_108 𝔥, a γ x = aux_sym_47 δ.1.1 x}
      one_mem' := ⟨1, one_mem _, fun x h => (d.mul x h).1.trans (aux_eq_lem_2299 aux_sym_1247 x).symm⟩
      mul_mem' := fun ⟨γ, u, v⟩ ⟨γ', u', v'⟩ => ⟨γ * γ', mul_mem u u', aux_sym_2765 _ _ _ _ v v'⟩
      inv_mem' := fun ⟨γ, u, v⟩ => ⟨γ⁻¹, inv_mem u, aux_sym_1850 _ _ v⟩ }
  have h_step_43865 : Γ.FiniteIndex := by
    obtain ⟨Λ, h_step_42080, h⟩ := aux_sym_9054
    choose c hc using fun δ : Λ => h δ δ.2
    have : Finite (Λ ⧸ Γ.subgroupOf Λ) := Finite.of_injective (fun y => (QuotientGroup.mk (c y.out) : G ⧸ G₁)) fun y y' e => by
      rw [← y.out_eq', ← y'.out_eq']
      exact QuotientGroup.eq.2 ⟨_, QuotientGroup.eq.1 e, aux_sym_2765 _ _ _ _ (aux_sym_1850 _ _ (hc _)) (hc _)⟩
    have h1 : (Γ ⊓ Λ).index ≠ 0 := by
      rw [← Subgroup.relIndex_mul_index (inf_le_right : Γ ⊓ Λ ≤ Λ), Subgroup.inf_relIndex_right]
      exact mul_ne_zero Subgroup.index_ne_zero_of_finite h_step_42080.1
    exact ⟨fun e => h1 (Nat.eq_zero_of_zero_dvd (e ▸ Subgroup.index_dvd_of_le inf_le_left))⟩
  have st : ∀ E ⊆ aux_sym_108 𝔥, aux_decl_279 (fun δ : aux_sym_1148 𝔥 => aux_sym_47 δ.1.1) Γ E = aux_decl_279 a G₁ E := fun E h => Subset.antisymm
    (fun _ ⟨_, ⟨γ, u, v⟩, x, w, e⟩ => ⟨γ, u, x, w, e.trans (v x (h w)).symm⟩) fun _ ⟨γ, u, x, w, e⟩ =>
      (up γ u).elim fun δ v => ⟨⟨δ, v.1⟩, ⟨γ, u, v.2⟩, x, w, e.trans (v.2 x (h w))⟩
  have aux_sym_9323 : ∀ E ⊆ aux_sym_108 𝔥, aux_decl_279 a ⊤ (aux_decl_279 a G₁ E) = aux_decl_279 a ⊤ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, x, u, e⟩, e'⟩ => ⟨γ * δ, trivial, x, u, by rw [mu _ _ x (h u), ← e, e']⟩)
      fun _ ⟨γ, _, x, u, e⟩ => ⟨γ, trivial, x, ⟨1, one_mem _, x, u, (d.mul x (h u)).1.symm⟩, e⟩
  have aux_sym_4629 : ∀ γ, ∀ E ⊆ aux_sym_108 𝔥, a γ '' aux_decl_279 a G₁ E = aux_decl_279 a G₁ (a γ '' E) := fun γ E h => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
      exact ⟨_, aux_sym_9307.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← mu _ _ x (h u), ← mu _ _ x (h u), inv_mul_cancel_right]⟩
    · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, aux_sym_9307.conj_mem' s s1 γ, x, u, rfl⟩, by
        rw [← mu _ _ x (h u), ← mu _ _ x (h u), ← mul_assoc, mul_inv_cancel_left]⟩
  have cl : ∀ W, aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4531 𝔥 (fun δ : aux_sym_1148 𝔥 => aux_sym_47 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      aux_sym_223 (aux_sym_108 𝔥) (aux_sym_4913 𝔥) W ∧ aux_decl_279 a G₁ W = W := fun W =>
    (aux_sym_2967 Γ W).trans (and_congr_right fun h => by rw [st W (aux_iff_lem_658.1 h).1])
  obtain ⟨p1, p⟩ := aux_sym_4494 g 𝔥 _ _ _ 1 d0 Γ h_step_43865
  obtain ⟨⟨p2, -, aux_sym_2364, aux_sym_838, h_step_46753⟩, aux_sym_7726, -⟩ := p τ hτ
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065⟩ := q _ G a ⊤ (aux_sym_108 𝔥) _ (subgroupComplexNormDef 𝔥 a j ν ⊤) _ (AuxNs5216 𝔥 a ⊤) p1
    (fun x hx => ⟨(d.mul x hx).1, fun γ _ => ⟨am γ x hx, fun δ _ => mu δ γ x hx⟩⟩)
    (fun W h => by
      obtain ⟨h0, h3⟩ := (cl W).1 h
      obtain ⟨h1, h2⟩ := aux_iff_lem_658.1 h0
      refine ⟨(finite_range fun y : G ⧸ G₁ => a y.out '' W).subset ?_, fun γ _ => (cl _).2 ⟨aux_iff_lem_658.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ am γ x (h1 u), fun x u n => ?_⟩, by rw [← aux_sym_4629 γ W h1, h3]⟩⟩
      · rintro _ ⟨γ, -, rfl⟩
        obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul G₁ γ
        refine ⟨(γ : G ⧸ G₁), ?_⟩
        simp only [hs]
        exact Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨s, s.2, x, u, rfl⟩, (mu γ s x (h1 u)).symm.trans e⟩)
          fun _ ⟨x, u, e⟩ => ⟨_, h3.subset ⟨_, inv_mem s.2, x, u, rfl⟩,
            (mu _ _ x (h1 u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩
      obtain ⟨f, u1, aux_sym_8753, aux_sym_10939⟩ := h2 _ (am γ⁻¹ x u) fun v => n ⟨_, v, aux_sym_4725 γ x u⟩
      refine ⟨_, mem_of_complex_lem_10 d γ⁻¹ u1, aux_sym_8753, ?_⟩
      rintro _ ⟨y, aux_sym_2778, rfl⟩
      exact (congrArg f (aux_sym_7635 γ y (h1 aux_sym_2778))).trans (aux_sym_10939 y aux_sym_2778))
    (fun W => (aux_sym_4706 g 𝔥 G a j ν d ⊤ W).trans (and_congr_left fun e => ⟨fun h => (cl W).2 ⟨h, Subset.antisymm
      (fun _ ⟨γ, _, u⟩ => e.subset ⟨γ, trivial, u⟩) fun x u =>
        ⟨1, one_mem _, x, u, (d.mul x ((aux_iff_lem_658.1 h).1 u)).1.symm⟩⟩, fun h => ((cl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, aux_sym_5336, aux_sym_5555, rfl⟩ γ -
      obtain ⟨h_step_22272, aux_sym_8407, aux_sym_6691⟩ := aux_sym_94 l1 d γ 𝔨 aux_sym_5336
      exact ⟨h_step_22272, aux_sym_8407, aux_sym_6691 ▸ aux_sym_5555.image _, by rw [st _ (aux_lem_11839 aux_sym_5336), st _ (aux_lem_11839 aux_sym_8407), aux_sym_4629 γ _ (aux_lem_11839 aux_sym_5336), aux_sym_6691]⟩)
    (fun S' => ⟨fun ⟨𝔨, aux_sym_5336, aux_sym_5555, e⟩ => ⟨_, ⟨𝔨, aux_sym_5336, aux_sym_5555, rfl⟩, by
      rw [st _ (aux_lem_11839 aux_sym_5336)]; exact e.trans (aux_sym_9323 _ (aux_lem_11839 aux_sym_5336)).symm⟩, by
      rintro ⟨_, ⟨𝔨, aux_sym_5336, aux_sym_5555, rfl⟩, rfl⟩
      exact ⟨𝔨, aux_sym_5336, aux_sym_5555, by rw [st _ (aux_lem_11839 aux_sym_5336)]; exact aux_sym_9323 _ (aux_lem_11839 aux_sym_5336)⟩⟩) ⟨aux_sym_2364, h_step_46753⟩
  have hu : ∀ W, aux_decl_443 (fun p q => ∃ γ, q = a γ p) W = aux_decl_279 a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((aux_sym_4706 g 𝔥 G a j ν d ⊤ W).1 h).2, aux_sym_9620.1, ?_, aux_sym_9620.2⟩, aux_sym_4065 aux_sym_7726,
    aux_sym_6544 _ _ _ _ aux_sym_1323 aux_sym_9620 (aux_sym_4065 aux_sym_7726)⟩
  · have s := singleton_subset_iff.2 hx
    have b := p2 x hx
    rw [show aux_decl_443 (fun p q => ∃ γ ∈ Γ, q = aux_sym_47 γ.1.1 p) {x} = aux_decl_279 (fun δ : aux_sym_1148 𝔥 => aux_sym_47 δ.1.1) Γ {x} from Set.ext fun _ =>
      ⟨fun ⟨x, u, γ, v, e⟩ => ⟨γ, v, x, u, e⟩, fun ⟨γ, v, x, u, e⟩ => ⟨x, u, γ, v, e⟩⟩, st _ s] at b
    rw [hu, ← aux_sym_9323 _ s]
    exact aux_sym_1492 _ b
  · rw [show aux_decl_20 _ _ _ = _ from aux_sym_4257]
    exact aux_sym_838

end aux_sym_2281.MatrixDetNs47
