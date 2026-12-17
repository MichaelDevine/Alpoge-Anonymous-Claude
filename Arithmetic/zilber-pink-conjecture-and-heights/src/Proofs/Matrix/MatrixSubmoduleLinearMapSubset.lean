import Proofs.Matrix.MatrixSubmoduleSubgroup6
import Proofs.Matrix.MatrixDetSubmodule68
import Proofs.Matrix.MatrixSubmoduleLinearMapEq59

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_305
open Matrix Complex aux_sym_6671 aux_sym_6671.L AuxNs1671 AuxNs1671.S Set aux_sym_9078.F
open AuxNs1671.AuxNs30 (aux_sym_344 aux_eq_lem_10280 AuxStruct232 aux_sym_9214 of_complex_lem_121 complex_mem_lem_27 aux_sym_4811 complex_mem_lem_14 aux_eq_lem_4171)
open aux_sym_2832 (aux_sym_2758)
open AuxNs383.aux_sym_5238 (aux_sym_9434 aux_subset_lem_65)

section
variable {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} {aux_sym_5458 AuxNs4330 : Set A → Prop} {c : ℕ}
theorem aux_subset_lem_59 (cl : ∀ W, aux_sym_223 X 𝓖 W → aux_sym_223 X 𝓕 W) {W} (w : auxDef_14139 X 𝓕 W) :
    ∃ W', auxDef_14139 X 𝓖 W' ∧ W ⊆ W' ∧ ∀ Z, aux_sym_223 X 𝓖 Z → W ⊆ Z → W' ⊆ Z := by
  have k : ∀ Z, aux_sym_223 X 𝓖 Z → W ⊆ Z → {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} ⊆ Z := by
    rintro _ ⟨T, t, rfl⟩ s x m
    exact ⟨m.1, fun f u => m.2 f ⟨t u, fun y v => (s v).2 f u⟩⟩
  have s : W ⊆ {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} := fun x m => ⟨aux_subset_lem_65 w.1 m, fun f u => u.2 x m⟩
  exact ⟨_, ⟨⟨_, fun _ u => u.1, rfl⟩, w.2.1.mono s, fun Y Z y z u =>
    (w.2.2 Y Z (cl Y y) (cl Z z) (s.trans u)).imp (k Y y) (k Z z)⟩, s, k⟩
theorem aux_lem_6894 (cl : ∀ W, aux_sym_223 X 𝓖 W → aux_sym_223 X 𝓕 W) (aux_sym_6682 : ∀ W, auxDef_14139 X 𝓖 W → auxDef_14139 X 𝓕 W)
    (aux_sym_3558 : ∀ W, auxDef_14139 X 𝓖 W → dim X 𝓕 W = dim X 𝓖 W + c ∧ BddAbove (aux_decl_20 X 𝓕 W)) (top : AuxNs4330 X)
    (s1 : ∀ S, AuxNs4330 S → aux_sym_5458 S ∧ auxDef_14139 X 𝓖 S) (s2 : ∀ S W, aux_sym_5458 S → auxDef_14139 X 𝓖 W → W ⊆ S → AuxNs4330 S) {V W} (v : aux_sym_223 X 𝓖 V)
    (o : auxDef_1201 X 𝓖 AuxNs4330 V W) : auxDef_1201 X 𝓕 aux_sym_5458 V W := by
  have sd : ∀ Y Y', W ⊆ Y → Y ⊆ Y' → Y' ⊆ X → (∀ Z, aux_sym_223 X 𝓖 Z → Y ⊆ Z → Y' ⊆ Z) →
      sInf {n | ∃ S, aux_sym_5458 S ∧ Y ⊆ S ∧ dim X 𝓕 S = n} = sInf {n | ∃ S, AuxNs4330 S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n} + c := fun Y Y' a b x k => by
    obtain ⟨S, p, q, e⟩ := Nat.sInf_mem (s := {n | ∃ S, AuxNs4330 S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n}) ⟨_, X, top, x, rfl⟩
    obtain ⟨S', p', q', e'⟩ := Nat.sInf_mem (s := {n | ∃ S, aux_sym_5458 S ∧ Y ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, X, (s1 X top).1, b.trans x, rfl⟩
    have t := s2 S' W p' o.1 (a.trans q')
    refine le_antisymm (Nat.sInf_le ⟨S, (s1 S p).1, b.trans q, by rw [(aux_sym_3558 S (s1 S p).2).1, e]⟩) ?_
    rw [← e', (aux_sym_3558 S' (s1 S' t).2).1]
    refine Nat.add_le_add_right (Nat.sInf_le ?_) c
    exact ⟨S', t, k S' (s1 S' t).2.1 q', rfl⟩
  refine ⟨aux_sym_6682 W o.1, o.2.1, fun W' w l m => ?_⟩
  obtain ⟨W'', u1, aux_sym_8753, aux_sym_10939⟩ := aux_subset_lem_59 cl w
  have := o.2.2 W'' u1 (l.trans_subset aux_sym_8753) (aux_sym_10939 V v m)
  have d : dim X 𝓕 W' ≤ dim X 𝓕 W'' := csSup_le_csSup' (aux_sym_3558 _ u1).2 (AuxNs383.aux_sym_5238.aux_subset_lem_38 aux_sym_8753)
  unfold aux_sym_9078.F.aux_sym_3781 at this ⊢
  rw [sd W W subset_rfl subset_rfl (aux_subset_lem_65 o.1.1) fun _ _ => id, sd W' W'' l.1 aux_sym_8753 (aux_subset_lem_65 u1.1) aux_sym_10939, (aux_sym_3558 W o.1).1]
  rw [(aux_sym_3558 _ u1).1] at d
  omega
end

variable {n k δ : ℕ} {D : aux_sym_2482 n} {μ₀ μ s : aux_sym_3583 n ℂ} {Γ : Subgroup (aux_sym_5527 n)} {W Y Z S : Set (aux_sym_3583 n ℂ)} {F : aux_sym_3583 n ℂ → ℂ}
  {σ : Finset (aux_sym_3583 n ℚ)} {f : aux_sym_3583 n ℚ → AuxNs1671.aux_sym_2504 D μ₀ → ℂ} {B : AuxNs1671.aux_sym_2504 D μ₀}
abbrev aux_sym_3191 (D : aux_sym_2482 n) : Submodule ℂ (aux_sym_3583 n ℂ) := aux_sym_2832.submoduleDef_84 ℂ (D.u : Set (aux_sym_3583 n ℚ))
def aux_sym_3150 (D : aux_sym_2482 n) (μ₀ : aux_sym_3583 n ℂ) (Z : Set (aux_sym_3583 n ℂ)) : Set (aux_sym_3583 n ℂ) := {μ ∈ AuxNs1671.aux_sym_94 D μ₀ | ∀ s ∈ aux_sym_3191 D, aux_sym_344 D (-s) *ᵥ μ ∈ Z}
theorem aux_subset_lem_160 : aux_sym_3150 D μ₀ Z ⊆ Z := fun μ m => by simpa [aux_eq_lem_10280] using m.2 0 (zero_mem _)
theorem aux_subset_lem_105 (w : W ⊆ AuxNs1671.aux_sym_94 D μ₀) (h : AuxStruct23.aux_sym_744 D W) (l : W ⊆ Z) : W ⊆ aux_sym_3150 D μ₀ Z :=
  fun μ m => ⟨w m, fun _ u => l (h _ (neg_mem u) μ m)⟩
theorem aux_mem_lem_2712 (m : μ ∈ AuxNs1671.aux_sym_94 D μ₀) (h : μ ∉ aux_sym_3150 D μ₀ Z) : ∃ s ∈ aux_sym_3191 D, aux_sym_344 D (-s) *ᵥ μ ∉ Z := by
  by_contra! h'; exact h ⟨m, h'⟩
theorem aux_sym_304 {χ} {f : AuxNs1671.aux_sym_2504 D μ₀ → ℂ} (h : AuxNs1671.AuxNs2025 D.aux_decl_417 μ₀ Γ k χ f) : AuxNs1671.AuxNs2025 D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem aux_lem_21834 (h : AuxNs200 D μ₀ Γ δ Z) : AuxNs200 D.aux_decl_417 μ₀ Γ δ Z := h.imp fun _ t => ⟨fun _ y =>
  let ⟨k, l, σ, f, p, q⟩ := t.1 y
  ⟨k, l, σ, f, fun χ o => ⟨(p χ o).1, ⟨(p χ o).2.1.1, (p χ o).2.1.2, (p χ o).2.1.3, (p χ o).2.1.4, (p χ o).2.1.5⟩, fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩, t.2⟩
theorem aux_decl_170 (h : μ ∈ AuxNs1671.aux_sym_8060 D) (u : s ∈ G D ℂ 2) : ad D.L ℂ s *ᵥ μ = s := by
  obtain ⟨J, v, t, h, aux_sym_6589, ht, rfl⟩ := h
  have v1 : aux_sym_135 v ∈ G D ℂ 1 := complex_mem_lem_14 aux_sym_6589
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal =
      1 + ad D.L ℂ (aux_sym_135 v) + (2 : ℂ)⁻¹ • (ad D.L ℂ (aux_sym_135 v) * ad D.L ℂ (aux_sym_135 v)) := by
    have a : ofRealHom.mapMatrix (ad D.L ℝ v) = ad D.L ℂ (aux_sym_135 v) := AuxNs1671.S.aux_eq_lem_10227 ofRealHom v
    show ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, aux_eq_lem_11633, map_pow, a, pow_two]
  have z : ∀ x, ad D.L ℂ s *ᵥ ad D.L ℂ (aux_sym_135 v) *ᵥ x = 0 := fun x => by
    rw [aux_sym_211, aux_sym_2068 u v1, aux_eq_zero_lem_1359, zero_mulVec, aux_sym_10300 v1 (aux_sym_4811 u x), add_zero]
  have j : ad D.L ℂ s *ᵥ aux_sym_135 J = 0 := by
    have : ∀ x ∈ G D ℝ 2, ad D.L ℂ (aux_sym_135 J) *ᵥ aux_sym_135 x = 0 := fun x m => by
      have := congrArg (fun y : aux_sym_3583 n ℝ => ofRealHom ∘ y) (h.2.2.2 x m)
      simp only [AuxStruct23.aux_eq_lem_1058, AuxStruct23.aux_eq_lem_10227] at this
      exact this.trans (funext fun _ => ofReal_zero)
    obtain ⟨p, p1, q, aux_sym_1323, rfl⟩ := AuxNs1671.AuxNs30.of_complex_lem_855 u
    rw [aux_eq_lem_10312, mulVec_add, mulVec_smul, this p p1, this q aux_sym_1323, smul_zero, add_zero, neg_zero]
  rw [e, show (fun i => -I * J i - D.w i / 2 : aux_sym_3583 n ℂ) = (-I) • aux_sym_135 J - (2 : ℂ)⁻¹ • aux_decl_221 ℂ D.w from funext fun i => by
    simp [aux_sym_135, AuxNs1671.aux_decl_221, div_eq_inv_mul], ← mulVec_mulVec, add_mulVec, one_mulVec, mulVec_add, aux_sym_6960 u (aux_sym_4811 ht _), add_zero, add_mulVec,
    add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, z, z, smul_zero, add_zero, add_zero,
    mulVec_sub, mulVec_smul, mulVec_smul, j, aux_eq_lem_3853 u]
  simp [smul_smul]
theorem aux_lem_26030 (aut : AuxNs1671.auxDef_11238) (p : μ₀ ∈ AuxNs1671.aux_sym_8060 D) (h : AuxNs1671.AuxNs5216 D μ₀ Γ S) : AuxNs1671.AuxNs5216 D.aux_decl_417 μ₀ Γ S :=
  (AuxStruct23.aux_iff_lem_637 (D := D.aux_decl_417) aut p).2 (((AuxStruct23.aux_iff_lem_637 aut p).1 h).imp fun _ u => ⟨⟨u.1.1, bot_le⟩, u.2⟩)
theorem aux_lem_14341 (aut : AuxNs1671.auxDef_11238) (p : μ₀ ∈ AuxNs1671.aux_sym_8060 D) (a : AuxNs1671.AuxNs326 D μ₀ Γ) (h : AuxNs1671.AuxNs5216 D.aux_decl_417 μ₀ Γ S) (w : AuxStruct23.aux_sym_744 D W) (m : μ ∈ W)
    (d : μ ∈ AuxNs1671.aux_sym_94 D μ₀) (l : W ⊆ S) : AuxNs1671.AuxNs5216 D μ₀ Γ S := by
  obtain ⟨U, u, t, rfl⟩ := (AuxStruct23.aux_iff_lem_637 (D := D.aux_decl_417) aut p).1 h
  refine (AuxStruct23.aux_iff_lem_637 aut p).2 ⟨U, ⟨u.1, fun x v => ?_⟩, t, rfl⟩
  have x1 : aux_decl_221 ℂ x ∈ aux_sym_3191 D := Submodule.subset_span ⟨x, v, rfl⟩
  choose γ g y aux_sym_2778 y2 using fun t : ℂ => l (w _ (Submodule.smul_mem _ t x1) μ m)
  have : Countable (aux_sym_5527 n) := Function.Injective.countable (β := Fin n → Fin n → ℤ) (Units.val_injective (α := aux_sym_5046 n ℤ))
  have : Uncountable ℂ := ofReal_injective.uncountable
  obtain ⟨t, t', e, ne⟩ := Function.not_injective_iff.1 (not_injective_uncountable_countable γ)
  have e2 : (t - t') • aux_decl_221 ℂ x = y t - y t' := by
    have k : ∀ t, AuxStruct23.ac (γ t) (y t) = μ + t • aux_decl_221 ℂ x := fun t => by
      rw [← y2, add_mulVec, one_mulVec, aux_decl_170 (connectedComponentIn_subset _ _ d) (complex_mem_lem_27 (Submodule.smul_mem _ t x1))]
    have f := AuxStruct23.aux_sym_5908.aux_sym_35 (a.1 _ (inv_mem (g t))) (complex_mem_lem_27 x1)
    rw [← AuxStruct23.aux_eq_lem_16411 (γ t) (y t), ← AuxStruct23.aux_eq_lem_16411 (γ t') (y t'), k, k, ← e, AuxStruct23.ac, AuxStruct23.ac, ← mulVec_sub, add_sub_add_left_eq_sub,
      ← sub_smul, mulVec_smul, f]
  have aux_sym_9368 : aux_decl_221 ℂ x ∈ aux_sym_2832.submoduleDef_84 ℂ (U : Set (aux_sym_3583 n ℚ)) :=
    (Submodule.smul_mem_iff _ (sub_ne_zero.2 ne)).1 (e2 ▸ sub_mem (aux_sym_2778 t).2 (aux_sym_2778 t').2)
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have := aux_sym_4674.1 aux_sym_9368 φ
  rwa [show φ ∘ aux_decl_221 ℂ x = x from funext fun i => LinearMap.congr_fun hφ (x i)] at this

variable (c : AuxStruct232 D μ₀)
include c
theorem shift (p : ∀ χ ∈ σ, AuxNs1671.AuxNs2025 D μ₀ Γ k χ (f χ)) (q : ∀ μ B, AuxNs1671.AuxNs564 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (y : AuxNs1671.AuxNs564 D μ₀ μ B) (u : s ∈ aux_sym_3191 D) : F (aux_sym_344 D (-s) *ᵥ μ) = 0 ↔ ∑ χ ∈ σ, aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s) * f χ B = 0 :=
  (q _ _ (c.of_complex_lem_632 (complex_mem_lem_27 u) y)).trans (Eq.to_iff (congrArg (· = 0) (Finset.sum_congr rfl fun χ v => (p χ v).index s (complex_mem_lem_27 u) _ _ y)))
theorem split (p : ∀ χ ∈ σ, AuxNs1671.AuxNs2025 D μ₀ Γ k χ (f χ)) (q : ∀ μ B, AuxNs1671.AuxNs564 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (m : μ ∈ AuxNs1671.aux_sym_94 D μ₀) (u : s ∈ aux_sym_3191 D) (ne : F (aux_sym_344 D (-s) *ᵥ μ) ≠ 0) : ∃ σ' ⊆ σ, (∀ χ ∈ σ', ∀ χ' ∈ σ', aux_sym_9214 D χ χ') ∧
      ∃ Φ : aux_sym_3583 n ℂ → ℂ, (∀ μ B, AuxNs1671.AuxNs564 D μ₀ μ B → (Φ μ = 0 ↔ ∑ χ ∈ σ', f χ B = 0)) ∧ Φ μ ≠ 0 ∧
        ∀ μ' ∈ AuxNs1671.aux_sym_94 D μ₀, (∀ s ∈ aux_sym_3191 D, F (aux_sym_344 D (-s) *ᵥ μ') = 0) → Φ μ' = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : aux_sym_3583 n ℚ → Multiplicative (aux_sym_3191 D) →* ℂ, ∀ χ s, ψ χ s = aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ s.toAdd.1), by simp [aux_sym_2758]⟩, fun s t => by simp [aux_eq_lem_4171]⟩, fun _ _ => rfl⟩
  have aux_sym_10448 : ∀ (t : Multiplicative (aux_sym_3191 D)) B, ∑ χ ∈ σ, aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ t.toAdd.1) * f χ B =
      ∑ j ∈ σ.image ψ, (∑ χ ∈ σ with ψ χ = j, f χ B) * j t := fun t B => by
    rw [← Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ v => by rw [← (Finset.mem_filter.1 v).2, hψ, mul_comm]
  obtain ⟨B, y⟩ := c.ex μ m
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((aux_sym_10448 (.ofAdd ⟨s, u⟩) B).symm.trans_ne (mt (shift c p q y u).2 ne))
  have aux_sym_4870 : ∀ χ ∈ σ.filter (ψ · = j), ∀ χ' ∈ σ.filter (ψ · = j), aux_sym_9214 D χ χ' := fun χ v χ' v' => of_complex_lem_121 fun s u =>
    (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by rw [(Finset.mem_filter.1 v).2.trans (Finset.mem_filter.1 v').2.symm, hψ]; rfl)
  obtain ⟨χ₁, aux_sym_9003, e1⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, -, a2⟩ := c.aux_sym_4531 (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = j, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, aux_sym_4870 χ v χ₁ (Finset.mem_filter.2 ⟨aux_sym_9003, e1⟩)⟩)
  simp only [Finset.sum_apply] at a2
  refine ⟨_, Finset.filter_subset _ _, aux_sym_4870, Φ, a2, mt (a2 μ B y).1 (left_ne_zero_of_mul ne), fun μ' m' z => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' m'
  refine (a2 μ' B' y').2 (linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B')
    (funext fun t => ?_) _ o)
  rw [Finset.sum_apply]
  exact (aux_sym_10448 t B').symm.trans ((shift c p q y' t.toAdd.2).1 (z _ t.toAdd.2))
theorem aux_lem_2064 (h : aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ) Z) : aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ) (aux_sym_3150 D μ₀ Z) :=
  aux_sym_9434.2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := aux_mem_lem_2712 m z
    obtain ⟨F, ⟨k, σ, f, p, q⟩, aux_sym_6691, aux_sym_5404⟩ := (aux_sym_9434.1 h).2 _ (c.complex_fld_18 μ m _ (neg_mem (complex_mem_lem_27 u))) t
    obtain ⟨σ', l, aux_sym_4870, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => aux_sym_304 (p χ v).1) q m u aux_sym_6691
    exact ⟨Φ, ⟨k, σ', f, fun χ v => ⟨aux_sym_304 (p χ (l v)).1, aux_sym_4870 χ v⟩, a1⟩, a2, fun μ' m' => a3 μ' m'.1 fun s u => aux_sym_5404 _ (m'.2 s u)⟩⟩
theorem aux_lem_13877 (h : AuxNs200 D.aux_decl_417 μ₀ Γ δ Z) : AuxNs200 D μ₀ Γ δ (aux_sym_3150 D μ₀ Z) :=
  (aux_sym_9434 (X := AuxNs1671.aux_sym_94 D μ₀) (𝓕 := complexFinsetSumDef_3 D μ₀ Γ δ)).2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := aux_mem_lem_2712 m z
    obtain ⟨F, ⟨k, kl, σ, f, p, q⟩, aux_sym_6691, aux_sym_5404⟩ := ((aux_sym_9434 (X := AuxNs1671.aux_sym_94 D μ₀) (𝓕 := complexFinsetSumDef_3 D.aux_decl_417 μ₀ Γ δ)).1 h).2 _
      (c.complex_fld_18 μ m _ (neg_mem (complex_mem_lem_27 u))) t
    obtain ⟨σ', l, aux_sym_4870, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => aux_sym_304 (p χ v).2.1) q m u aux_sym_6691
    exact ⟨Φ, ⟨k, kl, σ', f, fun χ v => ⟨(p χ (l v)).1, aux_sym_304 (p χ (l v)).2.1, aux_sym_4870 χ v⟩, a1⟩, a2,
      fun μ' m' => a3 μ' m'.1 fun s u => aux_sym_5404 _ (m'.2 s u)⟩⟩
theorem aux_mem_lem_752 (y : aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ) Y) (z : aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ) Z)
    (m : μ ∈ aux_sym_3150 D μ₀ (Y ∪ Z)) : μ ∈ aux_sym_3150 D μ₀ Y ∪ aux_sym_3150 D μ₀ Z := by
  by_contra h
  obtain ⟨s, u, t⟩ := aux_mem_lem_2712 m.1 (mt Or.inl h)
  obtain ⟨s', u', t'⟩ := aux_mem_lem_2712 m.1 (mt Or.inr h)
  obtain ⟨B, b⟩ := c.ex μ m.1
  have L : ∀ t : ℂ, s + t • (s' - s) ∈ aux_sym_3191 D := fun t => add_mem u (Submodule.smul_mem _ t (sub_mem u' u))
  have k : ∀ {Y}, aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ) Y → ∀ t₀ : ℂ, aux_sym_344 D (-(s + t₀ • (s' - s))) *ᵥ μ ∉ Y → ∃ φ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ univ ∧ φ t₀ ≠ 0 ∧ ∀ t, aux_sym_344 D (-(s + t • (s' - s))) *ᵥ μ ∈ Y → φ t = 0 := fun y t₀ n => by
    obtain ⟨F, ⟨k, σ, f, p, q⟩, aux_sym_6691, aux_sym_5404⟩ := (aux_sym_9434.1 y).2 _ (c.complex_fld_18 μ m.1 _ (neg_mem (complex_mem_lem_27 (L t₀)))) n
    have sh := fun t => shift (D := D) c (f := f) (fun χ v => aux_sym_304 (p χ v).1) q b (L t)
    refine ⟨fun t => ∑ χ ∈ σ, aux_sym_2758 (aux_decl_221 ℂ χ ⬝ᵥ (s + t • (s' - s))) * f χ B, fun t _ => Differentiable.analyticAt ?_ t,
      mt (sh t₀).2 aux_sym_6691, fun t v => (sh t).1 (aux_sym_5404 _ v)⟩
    simp only [aux_sym_2758, dotProduct_add, dotProduct_smul, smul_eq_mul]
    fun_prop
  obtain ⟨φ, a1, a2, a3⟩ := k y 0 (by rwa [zero_smul, add_zero])
  obtain ⟨φ', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := k z 1 (by rwa [one_smul, add_sub_cancel])
  rcases a1.eq_zero_or_eq_zero_of_mul_eq_zero aux_sym_8407 (fun t _ => mul_eq_zero.2 ((m.2 _ (L t)).imp (a3 t) (aux_sym_5404 t))) isPreconnected_univ
    with o | o
  exacts [a2 (o 0 trivial), aux_sym_6691 (o 1 trivial)]
theorem aux_decl_809 (a : AuxNs1671.AuxNs326 D μ₀ Γ) (w : auxDef_14139 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ) W) :
    auxDef_14139 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ) W :=
  have h := (c.aux_lem_15976 a W).1 w.1
  ⟨h.1, w.2.1, fun _ _ y z l => (w.2.2 _ _ (aux_lem_2064 c y) (aux_lem_2064 c z) fun _ m =>
    aux_mem_lem_752 c y z (aux_subset_lem_105 (aux_subset_lem_65 w.1) (AuxStruct23.aux_lem_728 h.2) l m)).imp (·.trans aux_subset_lem_160) (·.trans aux_subset_lem_160)⟩

end AuxNs5875.aux_sym_305
