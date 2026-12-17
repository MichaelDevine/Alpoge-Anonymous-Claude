import Proofs.Valuation.ValuationDerivationPoly13

noncomputable section
namespace aux_sym_5167.AuxNs899
open aux_sym_5167.AuxNs3564 Classical
namespace AuxNs3877

section numberFieldPlaceDef_15
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p

theorem aux_sym_9805 (x y z : K) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have h := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

theorem aux_sym_9983 (x y : K) : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa using aux_sym_9805 x y 0

def aux_sym_10991 (S : Set K) : K := if 0 ∈ S then 0 else Classical.epsilon (· ∈ S)
def aux_sym_6407 (b r : K) : Set K := {x | ‖x - b‖ < ‖r‖}
def aux_sym_3044 (b r : K) : Set K := {x | ‖x - b‖ ≤ ‖r‖}
def aux_sym_357 (Z : Set K) (r b : K) : K := if (Z ∩ aux_sym_6407 b r).Nonempty then aux_sym_10991 (Z ∩ aux_sym_6407 b r) else aux_sym_10991 (aux_sym_6407 b r)

theorem aux_mem_lem_2484 {S : Set K} (h : S.Nonempty) : aux_sym_10991 S ∈ S := by
  unfold aux_sym_10991
  split_ifs with h0
  · exact h0
  · exact Classical.epsilon_spec h

theorem aux_eq_zero_lem_1704 {S : Set K} (h : 0 ∈ S) : aux_sym_10991 S = 0 := if_pos h

theorem aux_eq_lem_9217 {b b' r : K} (h : ‖b - b'‖ < ‖r‖) : aux_sym_6407 b r = aux_sym_6407 b' r := by
  ext x
  exact ⟨fun hx => (aux_sym_9805 x b b').trans_lt (max_lt hx h),
    fun hx => (aux_sym_9805 x b' b).trans_lt (max_lt hx (by rwa [norm_sub_rev]))⟩

theorem eq_of_norm_lem_5 {b b' r : K} (h : ‖b - b'‖ ≤ ‖r‖) : aux_sym_3044 b r = aux_sym_3044 b' r := by
  ext x
  exact ⟨fun hx => (aux_sym_9805 x b b').trans (max_le hx h),
    fun hx => (aux_sym_9805 x b' b).trans (max_le hx (by rwa [norm_sub_rev]))⟩

theorem aux_mem_lem_799 {b r : K} (h : r ≠ 0) : b ∈ aux_sym_6407 b r := by simp [aux_sym_6407, h]

theorem aux_mem_lem_1624 (b r : K) : b ∈ aux_sym_3044 b r := by simp [aux_sym_3044]

theorem aux_mem_lem_1882 (Z : Set K) {r : K} (h : r ≠ 0) (b : K) : aux_sym_357 Z r b ∈ aux_sym_6407 b r := by
  unfold aux_sym_357
  split_ifs with h0
  · exact (aux_mem_lem_2484 h0).2
  · exact aux_mem_lem_2484 ⟨b, aux_mem_lem_799 h⟩

theorem aux_lem_166 {c a : K} (h : AuxStruct101 c a ∨ a = 0) : ‖a‖ < 1 := h.elim (·.1) fun h => by simp [h]

theorem move {c a b r : K} (h : ‖c‖ < max ‖a‖ ‖r‖) (hb : ‖a - b‖ ≤ ‖r‖) : ‖c‖ < max ‖b‖ ‖r‖ :=
  h.trans_le (max_le ((aux_sym_9983 a b).trans (max_le (hb.trans (le_max_right _ _)) (le_max_left _ _))) (le_max_right _ _))

theorem of_norm_lem_38 {c a r b x : K} (h : aux_sym_7570 c a r) (hb : ‖b - a‖ ≤ ‖r‖) (h0 : 0 ∉ aux_sym_6407 b r) (hx : x ∈ aux_sym_6407 b r) :
    AuxStruct101 c x := by
  have hxa : ‖x - a‖ ≤ ‖r‖ := (aux_sym_9805 x b a).trans (max_le (le_of_lt hx) hb)
  have hr : ‖r‖ ≤ ‖x‖ := by
    by_contra hlt
    apply h0
    rw [← aux_eq_lem_9217 hx]
    simpa [aux_sym_6407] using hlt
  refine ⟨(aux_sym_9983 x a).trans_lt (max_lt (hxa.trans_lt h.2.2.1) (aux_lem_166 h.1)), Or.inr ?_⟩
  have := move h.2.2.2 (b := x) (by rwa [norm_sub_rev])
  rwa [max_eq_left hr] at this

structure aux_sym_6503 (c : K) where
  Z : Set K
  G : Finset K
  fin : Z.Finite
  zero : 0 ∈ Z
  ok : ∀ z ∈ Z, AuxStruct101 c z ∨ z = 0
  aux_sym_6549 : ∀ g ∈ G, g ≠ 0 ∧ ‖g‖ < 1
  inj : ∀ g ∈ G, ∀ g' ∈ G, ‖g‖ = ‖g'‖ → g = g'
  aux_sym_7269 : ∃ g ∈ G, ‖c‖ < ‖g‖
  dist : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∃ g ∈ G, ‖g‖ = ‖z - z'‖

variable {c : PadicAlgCl p} (Q : aux_sym_6503 c)
def aux_sym_6503.V : Type := {q : K × K // q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ aux_sym_7570 c q.1 q.2 ∧ aux_sym_10991 (Q.Z ∩ aux_sym_3044 q.1 q.2) = q.1}
def aux_sym_6503.auxDef_1627 (r r' : K) : Prop := ‖r‖ < ‖r'‖ ∧ ∀ g ∈ Q.G, ¬ (‖r‖ < ‖g‖ ∧ ‖g‖ < ‖r'‖)

theorem aux_sym_6503.aux_lem_200 : Finite Q.V :=
  ((Q.fin.prod Q.G.finite_toSet).subset fun _ h => ⟨h.1, h.2.1⟩ :
    {q : K × K | q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ aux_sym_7570 c q.1 q.2 ∧ aux_sym_10991 (Q.Z ∩ aux_sym_3044 q.1 q.2) = q.1}.Finite).to_subtype

theorem aux_sym_6503.norm_le_lem_5 {z r : K} (hz : z ∈ Q.Z) (hr : r ∈ Q.G) (h : ‖c‖ < max ‖z‖ ‖r‖) :
    ∃ x : Q.V, x.1.2 = r ∧ ‖z - x.1.1‖ ≤ ‖r‖ := by
  have hm := aux_mem_lem_2484 (S := Q.Z ∩ aux_sym_3044 z r) ⟨z, hz, aux_mem_lem_1624 z r⟩
  have hn : ‖z - aux_sym_10991 (Q.Z ∩ aux_sym_3044 z r)‖ ≤ ‖r‖ := by rw [norm_sub_rev]; exact hm.2
  exact ⟨⟨(aux_sym_10991 (Q.Z ∩ aux_sym_3044 z r), r), hm.1, hr, ⟨Q.ok _ hm.1, (Q.aux_sym_6549 r hr).1, (Q.aux_sym_6549 r hr).2, move h hn⟩,
    by rw [← eq_of_norm_lem_5 hn]⟩, rfl, hn⟩

theorem aux_sym_6503.aux_lem_98 (x : Q.V) (h : ‖x.1.1‖ ≤ ‖x.1.2‖) : x.1.1 = 0 :=
  x.2.2.2.2.symm.trans (aux_eq_zero_lem_1704 ⟨Q.zero, by simpa [aux_sym_3044] using h⟩)

theorem aux_sym_6503.aux_sym_205 {a r r' : K} (ha : a ∈ Q.Z) (h : Q.auxDef_1627 r r') : Q.Z ∩ aux_sym_6407 a r' = Q.Z ∩ aux_sym_3044 a r := by
  ext z
  refine and_congr_right fun hz => ⟨fun h1 => ?_, fun h1 => lt_of_le_of_lt h1 h.1⟩
  by_contra h2
  have h3 : ‖r‖ < ‖z - a‖ := not_le.1 h2
  obtain ⟨g, hg, e⟩ := Q.dist z hz a ha (by rintro rfl; simp at h3; exact absurd h3 (not_lt.2 (norm_nonneg _)))
  exact h.2 g hg ⟨e ▸ h3, e ▸ h1⟩

theorem aux_sym_6503.aux_eq_lem_1546 (x : Q.V) {r' : K} (h : Q.auxDef_1627 x.1.2 r') : aux_sym_357 Q.Z r' x.1.1 = x.1.1 := by
  unfold aux_sym_357
  rw [Q.aux_sym_205 x.2.1 h, if_pos ⟨_, x.2.1, aux_mem_lem_1624 _ _⟩, x.2.2.2.2]

theorem aux_sym_6503.norm_eq_zero_lem_2 (x : Q.V) (b : K) (hb : ‖b - x.1.1‖ ≤ ‖x.1.2‖) :
    ‖aux_sym_357 Q.Z x.1.2 b - b‖ < ‖x.1.2‖ ∧ (AuxStruct101 c (aux_sym_357 Q.Z x.1.2 b) ∨ aux_sym_357 Q.Z x.1.2 b = 0) := by
  have hm := aux_mem_lem_1882 Q.Z x.2.2.2.1.2.1 b
  refine ⟨hm, ?_⟩
  by_cases h0 : (Q.Z ∩ aux_sym_6407 b x.1.2).Nonempty
  · rw [aux_sym_357, if_pos h0]; exact Q.ok _ (aux_mem_lem_2484 h0).1
  · exact Or.inl (of_norm_lem_38 x.2.2.2.1 hb (fun h => h0 ⟨0, Q.zero, h⟩) hm)

theorem aux_sym_6503.aux_sym_325 (t : K) (h : ∃ g ∈ Q.G, ‖t‖ < ‖g‖) : ∃ g ∈ Q.G, Q.auxDef_1627 t g := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖t‖ < ‖g‖).exists_min_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.2 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.1⟩)))⟩

theorem aux_sym_6503.aux_sym_277 (t : K) (h : ∃ g ∈ Q.G, ‖g‖ < ‖t‖) : ∃ g ∈ Q.G, Q.auxDef_1627 g t := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖g‖ < ‖t‖).exists_max_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.1 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.2⟩)))⟩

theorem aux_sym_6503.top : ∃ x : Q.V, x.1.1 = 0 ∧ Q.auxDef_1627 x.1.2 1 ∧ ∀ y : Q.V, (¬ ∃ g ∈ Q.G, ‖y.1.2‖ < ‖g‖) → y = x := by
  obtain ⟨aux_sym_6713, h0, hc⟩ := Q.aux_sym_7269
  obtain ⟨g, hg, hn⟩ := Q.aux_sym_277 1 ⟨aux_sym_6713, h0, by simpa using (Q.aux_sym_6549 aux_sym_6713 h0).2⟩
  have hle : ∀ g' ∈ Q.G, ‖g'‖ ≤ ‖g‖ := fun g' h' =>
    not_lt.1 fun h => hn.2 g' h' ⟨h, by simpa using (Q.aux_sym_6549 g' h').2⟩
  have key : ∀ y : Q.V, y.1.2 = g → y.1.1 = 0 := fun y e => by
    by_contra aux_sym_8036
    obtain ⟨g', h', e'⟩ := Q.dist _ y.2.1 0 Q.zero aux_sym_8036
    exact aux_sym_8036 (Q.aux_lem_98 y (by rw [e]; simpa [e'] using hle g' h'))
  obtain ⟨x, e, -⟩ := Q.norm_le_lem_5 Q.zero hg (lt_max_of_lt_right (hc.trans_le (hle aux_sym_6713 h0)))
  refine ⟨x, key x e, e ▸ hn, fun y hy => ?_⟩
  have e' : y.1.2 = g := Q.inj _ y.2.2.1 _ hg (le_antisymm (hle _ y.2.2.1) (not_lt.1 fun h => hy ⟨g, hg, h⟩))
  exact Subtype.ext (Prod.ext ((key y e').trans (key x e).symm) (e'.trans e.symm))

theorem aux_sym_6503.low : ∃ x : Q.V, x.1.1 = 0 ∧ Q.auxDef_1627 c x.1.2 ∧ ∀ y : Q.V, y.1.1 = 0 → Q.auxDef_1627 c y.1.2 → y = x := by
  obtain ⟨g, hg, hn⟩ := Q.aux_sym_325 c Q.aux_sym_7269
  obtain ⟨x, e, hx⟩ := Q.norm_le_lem_5 Q.zero hg (lt_max_of_lt_right hn.1)
  have x0 : x.1.1 = 0 := Q.aux_lem_98 x (by rw [e]; simpa using hx)
  refine ⟨x, x0, e ▸ hn, fun y aux_sym_3129 hy => Subtype.ext (Prod.ext (aux_sym_3129.trans x0.symm) ?_)⟩
  rw [e]
  exact Q.inj _ y.2.2.1 _ hg (le_antisymm (not_lt.1 fun h => hy.2 g hg ⟨hn.1, h⟩)
    (not_lt.1 fun h => hn.2 _ y.2.2.1 ⟨hy.1, h⟩))
end numberFieldPlaceDef_15

theorem ne_zero_of_valuation_lem_37 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, aux_sym_6360 (u g) = 0) (g h : F)
    (h0 : 0 < aux_sym_9748 (u (g / h))) : ¬ u (h / g) ≤ 1 ∧ (aux_sym_9748 (u g) ≠ 0 ∨ aux_sym_9748 (u h) ≠ 0) := by
  have aux_sym_8036 : u (g / h) ≠ 0 := fun e => by simp [e, aux_sym_9748] at h0
  have hg : u g ≠ 0 := fun e => aux_sym_8036 (by simp [e])
  have hh : u h ≠ 0 := fun e => aux_sym_8036 (by simp [e])
  have l1 := hu g
  have aux_sym_1247 := hu h
  rw [map_div₀] at h0 ⊢
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 hg
  obtain ⟨y, hy⟩ := WithZero.ne_zero_iff_exists.1 hh
  rw [← hx] at l1 h0 ⊢
  rw [← hy] at aux_sym_1247 h0 ⊢
  rw [← WithZero.coe_div] at h0 ⊢
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at l1 aux_sym_1247 h0 ⊢
  have e : (ofLex (Multiplicative.toAdd (x / y))).2 =
      (ofLex (Multiplicative.toAdd x)).2 - (ofLex (Multiplicative.toAdd y)).2 := rfl
  refine ⟨fun hle => ?_, by omega⟩
  rw [← WithZero.coe_one, WithZero.coe_le_coe, div_le_one'] at hle
  have := (Prod.Lex.le_iff (x := Multiplicative.toAdd y) (y := Multiplicative.toAdd x)).1 hle
  rw [l1, aux_sym_1247] at this
  rcases this with h | h
  · exact lt_irrefl _ h
  · omega

end AuxNs3877

end aux_sym_5167.AuxNs899
