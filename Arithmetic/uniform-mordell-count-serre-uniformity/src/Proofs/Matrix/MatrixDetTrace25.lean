module
public import Proofs.Matrix.MatrixDetTrace26

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 Matrix
open scoped MatrixGroups

namespace AuxNs726

variable {p : ℕ} [Fact p.Prime]

private def auxDef_396 (m : ℕ) : ℕ := 2 ^ m

private theorem aux_lt_lem_1315 (n m : ℕ) (hn : n ≠ 0) (hm : 8 * n ≤ m) : (144 + 1) ^ n < auxDef_396 m := by
  have h1 : (144 + 1) ^ n < (2 ^ 8) ^ n := Nat.pow_lt_pow_left (by norm_num) hn
  rw [← pow_mul] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hm)

private theorem aux_le_lem_4997 (m : ℕ) (hm : 2 ^ 147 ≤ m) :
    2 < auxDef_396 m ∧ 10 ^ 4 ≤ auxDef_396 m ∧ (144 + 1) ^ 2 ^ 144 < auxDef_396 m := by
  have h_step_24143 : 14 ≤ m := le_trans (by norm_num) hm
  have aux_sym_8976 : 2 ^ 14 ≤ auxDef_396 m := Nat.pow_le_pow_right (by norm_num) h_step_24143
  refine ⟨lt_of_lt_of_le (by norm_num) aux_sym_8976, le_trans (by norm_num) aux_sym_8976, ?_⟩
  exact aux_lt_lem_1315 (2 ^ 144) m (pow_pos (by norm_num) _).ne' (le_trans (by norm_num) hm)

omit [Fact p.Prime] in
theorem aux_le_lem_673 (hp : auxDef_5059 ≤ p) :
    p ≠ 2 ∧ 10 ^ 4 ≤ p ∧ (144 + 1) ^ 2 ^ 144 < p := by
  have hT : auxDef_5059 = auxDef_396 (2 ^ 160) := rfl
  rw [hT] at hp
  obtain ⟨h2, h4, hR⟩ := aux_le_lem_4997 (2 ^ 160) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  exact ⟨(lt_of_lt_of_le h2 hp).ne', h4.trans hp, lt_of_lt_of_le hR hp⟩

theorem zmod_ne_zero_lem_8 (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have hle := Nat.le_of_dvd (by norm_num) h'
  have aux_sym_1561 := (Fact.out : p.Prime).two_le
  omega

theorem of_zmod_lem_160 (x₀ u w : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w) =
      x₀ ⬝ᵥ x₀ + 2 * s * (x₀ ⬝ᵥ u) + 2 * t * (x₀ ⬝ᵥ w) + s ^ 2 * (u ⬝ᵥ u)
        + 2 * s * t * (u ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ w) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm u x₀, dotProduct_comm w x₀, dotProduct_comm w u]
  ring

theorem eq_of_zmod_lem_297 (x₀ u w v : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ v = x₀ ⬝ᵥ v + s * (u ⬝ᵥ v) + t * (w ⬝ᵥ v) := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem zmod_ne_zero_of_finset_card_lem (hp : 10 ^ 4 ≤ p) (Z : Finset (Fin 3 → ZMod p)) (aux_sym_5944 : Z.card ≤ 200)
    (u : Fin 3 → ZMod p) : ∃ B : ZMod p, B ≠ 0 ∧ ∀ z ∈ Z, z ⬝ᵥ u ≠ B := by
  obtain ⟨B, hB⟩ : ∃ B : ZMod p, B ∉ insert 0 (Z.image fun z => z ⬝ᵥ u) := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (ZMod p)) ⊆ insert 0 (Z.image fun z => z ⬝ᵥ u) :=
      fun B _ => h B
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, ZMod.card] at hcard
    have h_step_35346 := (Finset.card_insert_le (0 : ZMod p) (Z.image fun z => z ⬝ᵥ u)).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans aux_sym_5944))
    omega
  rw [Finset.mem_insert, Finset.mem_image, not_or] at hB
  refine ⟨B, hB.1, fun z hz h_step_31160 => hB.2 ⟨z, hz, h_step_31160⟩⟩

theorem zmod_eq_lem_94 (u : Fin 3 → ZMod p) (hu : u ≠ 0) (B : ZMod p) :
    ∃ x₀ : Fin 3 → ZMod p, x₀ ⬝ᵥ u = B := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  refine ⟨(B / u i) • Pi.single i 1, ?_⟩
  rw [smul_dotProduct, single_one_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hi]

def zmodDef_164 (B : ZMod p) (u : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) :
    ZMod p :=
  2 * B * (i.1 0 0 / i.1 1 0) - 2 * (i.1 1 0)⁻¹ * (u ⬝ᵥ i.2)

def zmodDef_295 (w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (w ⬝ᵥ w)

def zmodDef_65 (x₀ w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  2 * (i.1 0 0 / i.1 1 0) * (x₀ ⬝ᵥ w) - 2 * (i.1 1 0)⁻¹ * (w ⬝ᵥ i.2)

def zmodDef_298 (x₀ : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (x₀ ⬝ᵥ x₀) - 2 * (i.1 1 0)⁻¹ * (x₀ ⬝ᵥ i.2)

theorem of_zmod_lem_8 (g : SL(2, ZMod p)) (x₀ u w v : Fin 3 → ZMod p) (B s t : ZMod p)
    (h_step_22072 : u ⬝ᵥ u = 0) (huw : u ⬝ᵥ w = 0) (hB : x₀ ⬝ᵥ u = B) :
    (g 0 0 * ((x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w))
        - 2 * ((x₀ + s • u + t • w) ⬝ᵥ v)) / g 1 0 =
      zmodDef_298 x₀ (g, v) + (zmodDef_164 B u (g, v) * s + zmodDef_295 w (g, v) * t ^ 2
        + zmodDef_65 x₀ w (g, v) * t) := by
  rw [of_zmod_lem_160, eq_of_zmod_lem_297, h_step_22072, huw, hB]
  simp only [zmodDef_298, zmodDef_164, zmodDef_295, zmodDef_65]
  ring

theorem card_le_of_matrix_det_lem (h_step_49374 : matrixDetTraceDef_2) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (aux_sym_6778 : J.trace = 0) (aux_sym_6395 : J.det ≠ 0) (aux_sym_5952 : J 1 0 ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ matrixZmodFinsetDef_7 J) (h_step_37202 : ∀ g ∈ s, g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (hV : V.card ≤ 36) (B : ZMod p) (hB : B ≠ 0)
    (u : Fin 3 → ZMod p) (z : ZMod p) :
    ((s ×ˢ V).filter fun i => zmodDef_164 B u i = z).card ≤ 144 := by
  have hper : ∀ v ∈ V, (s.filter fun g => zmodDef_164 B u (g, v) = z).card ≤ 4 := by
    intro v _
    refine le_trans (Finset.card_le_card ?_)
      (h_step_49374 p hp2 J aux_sym_6778 aux_sym_6395 aux_sym_5952 (2 * B) (-(2 * (u ⬝ᵥ v))) z
        (Or.inl (mul_ne_zero (zmod_ne_zero_lem_8 hp2) hB)))
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨hs hg.1, ?_⟩
    have h_step_42554 := h_step_37202 g hg.1
    rw [← hg.2]
    simp only [zmodDef_164]
    field_simp
    ring
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  calc ∑ v ∈ V, ∑ g ∈ s, (if zmodDef_164 B u (g, v) = z then 1 else 0)
      ≤ ∑ _v ∈ V, 4 := by
        refine Finset.sum_le_sum fun v aux_sym_6589 => ?_
        rw [← Finset.card_filter]
        exact hper v aux_sym_6589
    _ ≤ 144 := by
        rw [Finset.sum_const, smul_eq_mul]
        omega

theorem eq_of_matrix_det_lem (h_step_52836 : matrixDetTraceDef_3) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (aux_sym_6778 : J.trace = 0) (aux_sym_6395 : J.det ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ matrixZmodFinsetDef_7 J)
    (hsg : ∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (hν : ν ≠ 0)
    (hV : ∀ v ∈ V, v ⬝ᵥ v = ν) (x₀ u w : Fin 3 → ZMod p) (B : ZMod p) (hww : w ⬝ᵥ w ≠ 0)
    (h_step_6597 : ∀ y : Fin 3 → ZMod p, y ⬝ᵥ u = 0 → y ⬝ᵥ w = 0 → ∃ l : ZMod p, y = l • u)
    (h_step_26873 : ∀ v ∈ V, ∀ v' ∈ V, ∀ a b : ZMod p, u ≠ a • v + b • v') :
    ∀ i ∈ s ×ˢ V, ∀ j ∈ s ×ˢ V, zmodDef_164 B u i = zmodDef_164 B u j →
      zmodDef_295 w i = zmodDef_295 w j → zmodDef_65 x₀ w i = zmodDef_65 x₀ w j → i = j := by
  rintro ⟨g, v⟩ hi ⟨g', v'⟩ hj hf ha hb
  rw [Finset.mem_product] at hi hj
  simp only [zmodDef_164, zmodDef_295, zmodDef_65] at hf ha hb
  have h2 := zmod_ne_zero_lem_8 hp2
  have hα : g 0 0 / g 1 0 = g' 0 0 / g' 1 0 := mul_right_cancel₀ hww ha
  rw [hα] at hf hb
  have hfu : (g 1 0)⁻¹ * (u ⬝ᵥ v) = (g' 1 0)⁻¹ * (u ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (u ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (u ⬝ᵥ v')) := by
      linear_combination -hf
    exact mul_left_cancel₀ h2 this
  have hbw : (g 1 0)⁻¹ * (w ⬝ᵥ v) = (g' 1 0)⁻¹ * (w ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (w ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (w ⬝ᵥ v')) := by
      linear_combination -hb
    exact mul_left_cancel₀ h2 this
  obtain ⟨l, hl⟩ := h_step_6597 ((g 1 0)⁻¹ • v - (g' 1 0)⁻¹ • v')
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hfu, sub_self])
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hbw, sub_self])
  have h_step_51869 : (g 1 0)⁻¹ • v = (g' 1 0)⁻¹ • v' := by
    by_cases h_step_17229 : l = 0
    · rw [h_step_17229, zero_smul, sub_eq_zero] at hl
      exact hl
    · exfalso
      refine h_step_26873 v hi.2 v' hj.2 (l⁻¹ * (g 1 0)⁻¹) (-(l⁻¹ * (g' 1 0)⁻¹)) ?_
      funext k
      have hk := congrFun hl k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hk ⊢
      field_simp
      linear_combination -hk
  have h_step_12332 : v ⬝ᵥ v ≠ 0 := by rw [hV v hi.2]; exact hν
  have h_step_26391 : v' ⬝ᵥ v' = v ⬝ᵥ v := by rw [hV v hi.2, hV v' hj.2]
  rcases h_step_52836 p hp2 J aux_sym_6778 aux_sym_6395 g (hs hi.1) g' (hs hj.1) v v' h_step_12332 h_step_26391 (hsg g hi.1).1
      (hsg g' hj.1).1 hα h_step_51869 with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · rfl
  · exact absurd hj.1 (hsg g hi.1).2

theorem ne_zero_of_zmod_lem_9 {K : Type} [Field K] (ψ : AddChar (ZMod p) K) (a : ZMod p) : ψ a ≠ 0 := by
  intro h
  have h' := ψ.map_add_eq_mul a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at h'
  exact one_ne_zero h'

end AuxNs726

open AuxNs726 in
theorem aux_lem_3137 : AuxNs726 := by
  intro h_step_49374 h_step_42902 h_step_52836 h_step_18701 p _ K _ ψ J s V Z ν c hψ hp aux_sym_6778 aux_sym_6395 aux_sym_5952 hs hsne hsg h_step_30291
    h_step_33802 hν hV aux_sym_5944 hc
  obtain ⟨hp2, h_step_24319, h_step_40546⟩ := aux_le_lem_673 hp
  obtain ⟨u, w, hu0, h_step_22072, huw, hww, h_step_6597, h_step_26873⟩ := h_step_42902 p h_step_24319 V h_step_33802
  obtain ⟨B, hB0, h_step_10233⟩ := zmod_ne_zero_of_finset_card_lem h_step_24319 Z aux_sym_5944 u
  obtain ⟨x₀, hx₀⟩ := zmod_eq_lem_94 u hu0 B
  by_contra hcon
  push Not at hcon
  have aux_sym_6647 := h_step_18701 p K ψ (SL(2, ZMod p) × (Fin 3 → ZMod p)) (s ×ˢ V) (zmodDef_164 B u)
    (zmodDef_295 w) (zmodDef_65 x₀ w) (fun i => c i.1 i.2 * ψ (zmodDef_298 x₀ i)) 144 hψ h_step_40546
    (eq_of_matrix_det_lem h_step_52836 hp2 J aux_sym_6778 aux_sym_6395 s hs hsg V ν hν hV x₀ u w B hww h_step_6597 h_step_26873)
    (card_le_of_matrix_det_lem h_step_49374 hp2 J aux_sym_6778 aux_sym_6395 aux_sym_5952 s hs (fun g hg => (hsg g hg).1) V h_step_33802 B hB0 u)
    (by
      intro σ τ
      have hx : x₀ + σ • u + τ • w ∉ Z := by
        intro h_step_48475
        refine h_step_10233 _ h_step_48475 ?_
        rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hx₀,
          dotProduct_comm w u, h_step_22072, huw, smul_zero, smul_zero, add_zero, add_zero]
      rw [← hcon _ hx, Finset.sum_product]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun v _ => ?_
      rw [of_zmod_lem_8 g x₀ u w v B σ τ h_step_22072 huw hx₀, ψ.map_add_eq_mul (zmodDef_298 x₀ (g, v))]
      dsimp only
      ring)
  obtain ⟨g, hg⟩ := hsne
  obtain ⟨v, aux_sym_6589⟩ := h_step_30291
  have h0 := aux_sym_6647 (g, v) (Finset.mem_product.mpr ⟨hg, aux_sym_6589⟩)
  exact mul_ne_zero (hc g hg v aux_sym_6589) (ne_zero_of_zmod_lem_9 ψ _) h0

end aux_sym_5167.AuxNs105.aux_sym_66
