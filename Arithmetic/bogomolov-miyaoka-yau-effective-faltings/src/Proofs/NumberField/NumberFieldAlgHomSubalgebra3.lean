module
public import Proofs.NumberField.NumberFieldDerivationMatrix
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open NumberField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 AuxNs4790

namespace AuxNs2958

theorem aux_lem_7501 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem aux_sym_63 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {y : K} (hy : y ∈ z.A)
    (hy' : y⁻¹ ∈ z.A) (h₀ : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h : (⟨y⁻¹, hy'⟩ : z.A) * ⟨y, hy⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h₀)
  simp only [AuxStruct13.val, hy, hy', dite_true]
  rw [← map_mul, h, map_one]

theorem aux_le_lem_3410 (hL : AuxNs1230) {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F)
    {a b : ℕ} (h : a ≤ b) : w.bound (aux_decl_18 a) ≤ w.bound (aux_decl_18 b) := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have hc₀ : 0 < c :=
    Nat.pos_of_ne_zero fun h₀ => (Nat.factorial_pos b).ne' (by rw [hc, h₀, mul_zero])
  have hN : aux_decl_18 b = aux_decl_18 a * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w (aux_decl_18 a) ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

theorem mem_of_number_field_lem_4 (hC : AuxNs3617) {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k}
    {q s : ℕ} (𝒜 : V.AuxStruct20 q s) (O : ValuationSubring V.K) (hO : ∀ c : ℚ, (c : V.K) ∈ O) :
    ∃ i, ∀ j, 𝒜.t i j ∈ O := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    AuxNs711.aux_mem_lem_2063 (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, fun j => hx _ ((𝒜.aux_sym_9165 i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

abbrev auxDef_4941 {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ} (𝒜 : V.AuxStruct20 q s) :
    AuxNs1828 where
  K := V.K
  τ := Fin V.dim
  y := 𝒜.τ
  indep := 𝒜.independent

theorem aux_le_lem_110 {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ} (𝒜 : V.AuxStruct20 q s) :
    V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)

end AuxNs2958

open AuxNs2958 in
theorem aux_lem_14741 : AuxNs2958 := by
  intro hL hC G G' hGG' hS hT hP g k _ _ V q s 𝒜 hsize F _ _ _ P h_step_36880
  obtain ⟨hG, hG'⟩ := hGG'
  have hmono := Function.monotone_iterate_of_id_le (aux_sym_5016 hG)
  have h₁ : g ≤ G g := aux_sym_5016 hG g
  have h₂ : G g ≤ G (G g) := aux_sym_5016 hG _
  have h₃ : G (G g) ≤ G' g := (hmono (by norm_num : 2 ≤ 99) g).trans (hG' g)
  have h₄ : G (G (G g)) ≤ G' g := (hmono (by norm_num : 3 ≤ 99) g).trans (hG' g)
  have hqs : q + s ≤ g := hsize.1
  obtain ⟨z, h_step_7754, hz⟩ := hP k V q s 𝒜 F P (h_step_36880 0)
  have h_step_35843 : 𝒜.AuxNs32 (G (G g)) :=
    ⟨hsize.1.trans (h₁.trans h₂), fun i j => aux_lem_7501 (h₁.trans h₂) (hsize.2 i j)⟩
  rcases hz _ h_step_35843 with hex | hgen
  · exact Or.inl (aux_lem_7501 h₄ hex)
  refine Or.inr fun w i h_step_6270 j => ?_
  have : Nonempty (Fin s) := ⟨j⟩
  choose φ hφ using fun i => Finite.exists_max fun j => w.norm (P.aux_sym_42 (𝒜.t i j))
  have hinv : ∀ i, aux_sym_9536 (G g) 𝒜.τ (𝒜.t i (φ i))⁻¹ := fun i =>
    (hS.1 (auxDef_4941 𝒜) g _ _ (hsize.2 i (φ i)) (hsize.2 i (φ i))).2.2.2.1
  have hcard : Fintype.card (Fin V.dim) ≤ G g := by
    simpa using (aux_le_lem_110 𝒜).trans (by omega : s ≤ g) |>.trans h₁
  obtain ⟨i₀, hi₀⟩ := hT (auxDef_4941 𝒜) (G g) Empty (Fin (q + 1)) Empty.elim (fun i => (𝒜.t i (φ i))⁻¹)
    ⟨hcard, by simp, fun l => l.elim⟩
    ⟨hcard, by simpa using (by have := j.2; omega : q + 1 ≤ g).trans h₁, hinv⟩
    (fun O hO => by
      obtain ⟨i, hi⟩ := mem_of_number_field_lem_4 hC 𝒜 O hO.1
      refine ⟨i, ?_⟩
      have hle : O.valuation (𝒜.t i (φ i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hi _)
      calc (1 : _) = O.valuation (𝒜.t i (φ i) * (𝒜.t i (φ i))⁻¹) := by
            rw [mul_inv_cancel₀ (𝒜.ne_zero i (φ i)), map_one]
        _ = O.valuation (𝒜.t i (φ i)) * O.valuation (𝒜.t i (φ i))⁻¹ := map_mul _ _ _
        _ ≤ 1 * O.valuation (𝒜.t i (φ i))⁻¹ := by gcongr
        _ = _ := one_mul _)
    F z w hgen (fun i => i.elim)
  have hB : 1 ≤ w.bound (aux_decl_18 (G (G g))) := ((hL F).2.1 w _ 1).1
  have aux_sym_1515 : z.val (𝒜.t i₀ (φ i₀))⁻¹ = (z.val (𝒜.t i₀ (φ i₀)))⁻¹ :=
    aux_sym_63 z (hgen _ (aux_lem_7501 (h₁.trans h₂) (hsize.2 i₀ (φ i₀))))
      (hgen _ (aux_lem_7501 h₂ (hinv i₀))) (𝒜.ne_zero i₀ (φ i₀))
  have hmax : w.norm (P.aux_sym_42 (𝒜.t i₀ (φ i₀))) ≤ w.bound (aux_decl_18 (G (G g))) := by
    obtain ⟨-, h_step_27715, aux_sym_2555, -⟩ := (hL F).1 w (P.aux_sym_42 (𝒜.t i₀ (φ i₀))) 0
    rw [aux_sym_1515, h_step_7754, h_step_27715] at hi₀
    rcases aux_sym_2555.eq_or_lt with h0 | hpos
    · rw [← h0]; exact zero_le_one.trans hB
    · rwa [← div_eq_mul_inv, one_le_div hpos] at hi₀
  exact (h_step_6270.2 i₀ (h_step_36880 i₀) _ hB (fun j => (hφ i₀ j).trans hmax) j).trans
    (aux_le_lem_3410 hL w h₃)

end aux_sym_5167.AuxNs416
