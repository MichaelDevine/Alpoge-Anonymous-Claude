module
public import Proofs.NumberField.NumberFieldDerivationMatrix

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs5360
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.aux_sym_956 AuxNs4790

theorem aux_lem_7501 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F} (ht : aux_sym_6190 e t) :
    aux_sym_6190 e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, aux_sym_6589⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, aux_sym_6589⟩

theorem aux_sym_10705 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x :=
  aux_lem_7501 h hx

theorem aux_lem_19923 {e e' : ℕ} (h : e ≤ e') {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : AuxStruct13 K F}
    (hz : auxDef_12161 e' y z) : auxDef_12161 e y z :=
  fun f hf => hz f (aux_sym_10705 h hf)

theorem aux_sym_7553 {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ} {𝒜 : V.AuxStruct20 q s} {g g' : ℕ}
    (h : g ≤ g') (h𝒜 : 𝒜.AuxNs32 g) : 𝒜.AuxNs32 g' :=
  ⟨h𝒜.1.trans h, fun i j => aux_sym_10705 h (h𝒜.2 i j)⟩

theorem of_derivation_lem_169 {K ι : Type} [Field K] [CharZero K] {n : ℕ} {g g' : ℕ} (h : g ≤ g') {τ : Fin n → K}
    {aux_sym_1508 : Fin n → Derivation ℚ K K} {t : ι → K} {b : K} (hb : AuxNs5952 g τ aux_sym_1508 t b) : AuxNs5952 g' τ aux_sym_1508 t b := by
  intro O hO
  obtain ⟨u, hu, aux_sym_6589⟩ := hb O hO
  exact ⟨u, fun i => aux_sym_10705 h (hu i), aux_sym_6589⟩

theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 1 ≤ G b :=
  ((by omega : b + 1 ≤ b + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem aux_lem_611 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

theorem aux_lem_585 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [aux_lem_611 z ha, aux_lem_611 z hb, aux_lem_611 z (mul_mem ha hb), ← map_mul]
  rfl

theorem aux_lem_253 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) {n : ℕ} {K F : Type} [Field K] [CharZero K]
    [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {z : AuxStruct13 K F} {g : ℕ} (hz : auxDef_12161 (G g) y z)
    {c : K} (hc : aux_sym_9536 g y c) (h0 : c ≠ 0) :
    c ∈ z.A ∧ c⁻¹ ∈ z.A ∧ z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 := by
  have hci : aux_sym_9536 (G g) y c⁻¹ :=
    ((hS.1 ⟨K, Fin n, y, hy⟩ g c c hc hc).2.2.2.1 :)
  have aux_sym_7610 : c ∈ z.A := hz c (aux_sym_10705 ((Nat.le_succ g).trans (aux_sym_5016 hG g)) hc)
  have h_step_12898 : c⁻¹ ∈ z.A := hz _ hci
  have h1 : z.val c * z.val c⁻¹ = 1 := by
    rw [← aux_lem_585 z aux_sym_7610 h_step_12898, mul_inv_cancel₀ h0]
    rw [aux_lem_611 z (one_mem _)]
    exact map_one z.φ
  exact ⟨aux_sym_7610, h_step_12898, (inv_eq_of_mul_eq_one_right h1).symm, left_ne_zero_of_mul_eq_one h1⟩

theorem aux_lem_24743 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hS : AuxNs32.AuxNs263 G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {κ φ h : K} (hκ : aux_sym_9536 g y κ)
    (hφ : aux_sym_9536 g y φ) (hh : aux_sym_9536 g y h) :
    aux_sym_9536 (G (G g)) y (κ / φ) ∧ aux_sym_9536 (G (G (G g))) y (κ / φ * h) := by
  let E : AuxNs1828 := ⟨K, Fin n, y, hy⟩
  have hg : g ≤ G g := (Nat.le_succ g).trans (aux_sym_5016 hG g)
  have h_step_2695 : G g ≤ G (G g) := (Nat.le_succ _).trans (aux_sym_5016 hG _)
  have h_step_5317 : aux_sym_9536 (G g) y φ⁻¹ := ((hS.1 E g φ φ hφ hφ).2.2.2.1 :)
  have aux_sym_2075 : aux_sym_9536 (G (G g)) y (κ / φ) := by
    rw [div_eq_mul_inv]
    exact ((hS.1 E (G g) κ φ⁻¹ (aux_sym_10705 hg hκ) h_step_5317).2.1 :)
  exact ⟨aux_sym_2075, ((hS.1 E (G (G g)) (κ / φ) h aux_sym_2075 (aux_sym_10705 (hg.trans h_step_2695) hh)).2.1 :)⟩

end aux_sym_5167.AuxNs416.AuxNs5360
