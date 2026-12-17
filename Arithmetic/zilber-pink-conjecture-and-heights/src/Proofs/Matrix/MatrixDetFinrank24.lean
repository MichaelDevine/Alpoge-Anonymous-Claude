import Proofs.Matrix.MatrixDetTraceEq3
import Proofs.Convex.ConvexIntermediateFieldMatrix

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
open L (aux_sym_10576)

structure Val (K : Type) [Field K] where
  ν : AbsoluteValue K ℝ
  aux_sym_2268 : IsNonarchimedean ν
def aux_sym_10744 (l : ℕ) [Fact l.Prime] : Val ℚ_[l] := ⟨NormedField.toAbsoluteValue _, IsUltrametricDist.isNonarchimedean_norm⟩
section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] (v : Val K) {ι κ μ : Type}
def AuxNs34 (r : ℝ) (x : ι → K) : Prop := ∀ i, v.ν (x i) ≤ r
def aux_sym_8736 (r : ℝ) (A : Matrix ι κ K) : Prop := ∀ i j, v.ν (A i j) ≤ r
def aux_sym_7087 (r : ℝ) (P Q : Submodule K (aux_sym_3583 n K)) : Prop := ∀ x ∈ P, ∀ s, 0 ≤ s → AuxNs34 v s x → ∃ y ∈ Q, AuxNs34 v s y ∧ AuxNs34 v (r * s) (x - y)
variable {v} {r s : ℝ}
theorem aux_le_lem_93 {f : ι → K} (t : Finset ι) (h0 : 0 ≤ r) (h : ∀ i ∈ t, v.ν (f i) ≤ r) : v.ν (∑ i ∈ t, f i) ≤ r :=
  Finset.sum_induction f (v.ν · ≤ r) (fun a b p q => (v.aux_sym_2268 a b).trans (max_le p q)) (by simpa using h0) h
theorem AuxNs34.add {x y : ι → K} (a : AuxNs34 v r x) (b : AuxNs34 v r y) : AuxNs34 v r (x + y) := fun i => (v.aux_sym_2268 _ _).trans (max_le (a i) (b i))
theorem aux_sym_8736.add {A B : Matrix ι κ K} (a : aux_sym_8736 v r A) (b : aux_sym_8736 v r B) : aux_sym_8736 v r (A + B) := fun i => AuxNs34.add (a i) (b i)
theorem aux_sym_8736.aux_sym_317 [Fintype κ] {A : Matrix ι κ K} {x : κ → K} (a : aux_sym_8736 v r A) (b : AuxNs34 v s x) (p : 0 ≤ r) (q : 0 ≤ s) :
    AuxNs34 v (r * s) (A *ᵥ x) := fun i => aux_le_lem_93 _ (mul_nonneg p q) fun j _ =>
  (map_mul _ _ _).trans_le (mul_le_mul (a i j) (b j) (v.ν.nonneg _) p)
theorem aux_sym_8736.mul [Fintype κ] {A : Matrix ι κ K} {B : Matrix κ μ K} (a : aux_sym_8736 v r A) (b : aux_sym_8736 v s B) (p : 0 ≤ r) (q : 0 ≤ s) :
    aux_sym_8736 v (r * s) (A * B) := fun i j => a.aux_sym_317 (x := fun k => B k j) (fun k => b k j) p q i
theorem aux_lem_25994 : aux_sym_8736 v 1 (1 : aux_sym_5046 n K) := fun i j => by rw [one_apply]; split_ifs <;> simp
variable (v)
def wt (h : aux_sym_3583 n K) (i : ℤ) : Submodule K (aux_sym_3583 n K) := Module.End.eigenspace (ad L K h).mulVecLin i
def lo (h : aux_sym_3583 n K) (i : ℤ) : Submodule K (aux_sym_3583 n K) := ⨆ j ≤ i, wt L h j
def aux_sym_9732 (c : ℕ) (h : aux_sym_3583 n K) : Prop := ⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i = ⊤
def AuxNs149 (c : ℕ) (b : ℝ) : Prop := n + 2 ≤ c ∧ 1 ≤ b * v.ν ((2 * c).factorial * (aux_sym_9261 L K).det)
def aux_sym_5619 (K : Type) [Field K] : Set (aux_sym_5046 n K) := {z | ∀ x, z * ad L K x = ad L K x * z}
def aux_decl_411 (S : Set (aux_sym_5046 n K)) : Subgroup (GL (Fin n) K) := (Submonoid.centralizer S).units
def aux_decl_371 (x : aux_sym_3583 n K) : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | g *ᵥ x = x}, fun a b => by rw [Set.mem_setOf_eq, ← mulVec_mulVec, b, a]⟩, one_mulVec x⟩
def G (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  Submonoid.units ⟨⟨{g | aux_sym_10576 L g}, aux_sym_10576.mul⟩, fun x => by rw [one_mul, mul_one, one_mulVec]⟩ ⊓ aux_decl_411 (aux_sym_5619 L K)
def aux_sym_10459 (r : ℝ) : Subgroup (GL (Fin n) K) := G L K ⊓ Submonoid.units ⟨⟨{g | aux_sym_8736 v 1 g ∧ aux_sym_8736 v |r| (g - 1)}, fun {g h} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, by
    rw [show g * h - 1 = g * (h - 1) + (g - 1) by noncomm_ring]
    exact aux_sym_8736.add (one_mul |r| ▸ a.1.mul b.2 one_pos.le (abs_nonneg r)) a.2⟩⟩, aux_lem_25994, fun i j => by simp⟩
def aux_sym_7328 (h : aux_sym_3583 n K) (r : ℝ) : Subgroup (GL (Fin n) K) := Submonoid.units ⟨⟨{g | aux_sym_8736 v 1 g ∧
    ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → AuxNs34 v s x → ∃ y ∈ lo L h i, AuxNs34 v s y ∧ AuxNs34 v (|r| * s) (g *ᵥ x - y)}, fun {g g'} a b =>
  ⟨one_mul (1 : ℝ) ▸ a.1.mul b.1 one_pos.le one_pos.le, fun i x m s p q => by
    obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := b.2 i x m s p q
    obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := a.2 i y aux_sym_2778 s p y2
    refine ⟨z, aux_sym_7014, aux_sym_619, ?_⟩
    rw [show (g * g') *ᵥ x - z = g *ᵥ (g' *ᵥ x - y) + (g *ᵥ y - z) by rw [mulVec_sub, mulVec_mulVec]; abel]
    exact AuxNs34.add (one_mul (|r| * s) ▸ a.1.aux_sym_317 h_step_28263 one_pos.le (by positivity)) aux_sym_2634⟩⟩,
  aux_lem_25994, fun i x m s p q => ⟨x, m, q, fun j => by simp; positivity⟩⟩
def aux_sym_5701 (b : ℝ) (g : GL (Fin n) K) : Prop := aux_sym_8736 v b g.1 ∧ aux_sym_8736 v b g⁻¹.1
variable [CharZero K]
def aux_sym_2678 (y : aux_sym_3583 n K) (g : GL (Fin n) K) : Prop := IsNilpotent (ad L K y) ∧ g.1 = IsNilpotent.exp (ad L K y)
def aux_sym_9965 (K : Type) [Field K] [CharZero K] : Subgroup (GL (Fin n) K) := .closure {g | ∃ y, aux_sym_2678 L y g}
def aux_sym_3254 (c : ℕ) (V : Submodule K (aux_sym_3583 n K)) (h : aux_sym_3583 n K) (r : ℝ) (u : GL (Fin n) K) : Prop := ∃ s : List (GL (Fin n) K),
  s.length ≤ c ∧ u = s.prod ∧ ∀ g ∈ s, ∃ y ∈ V ⊓ lo L (-h) (-1), AuxNs34 v r y ∧ aux_sym_2678 L y g
structure aux_sym_6522 (c : ℕ) (e : aux_sym_5046 n K) (h x E F : aux_sym_3583 n K) (B : Prop) : Prop where
  aux_sym_3817 : e * e = e ∧ eᵀ * aux_sym_9261 L K = aux_sym_9261 L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0)
  mem : e *ᵥ h = h ∧ e *ᵥ E = E ∧ e *ᵥ F = F ∧ ad L K (x - e *ᵥ x) * e = 0 ∧ h ≠ 0 ∧ E ≠ 0
  aux_sym_1289 : aux_sym_9732 L c h ∧ aux_sym_9732 L 2 x ∧ x ∈ wt L h 0 ∧ E ∈ wt L h 0 ∧ F ∈ wt L h 0
  aux_sym_7837 : ∀ y i k, e *ᵥ y = y → y ∈ wt L h i → y ∈ wt L x k → y ≠ 0 → i ≠ 0 → |k| ≤ 1 ∧ (¬ B → 0 ≤ i * k)
  one : ¬ B → E ∈ wt L x 1
  two : B → e *ᵥ x = x ∧ E ∈ wt L x 2 ∧ F ∈ wt L x (-2) ∧ ad L K E *ᵥ F = x ∧
    ∃ m, ∀ y i, e *ᵥ y = y → y ∈ wt L h i → y ≠ 0 → i = 0 ∨ |i| = m
end

def auxDef_959 (P : ℕ → ℕ → ∀ {n : ℕ} (_ : MatrixSumStruct n) {K : Type} [Field K] [CharZero K], Val K → ℝ → Prop) : Prop :=
  ∀ c, ∃ C, ∀ n (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K] (v : Val K) (b : ℝ), AuxNs149 L v c b → P c C L v b
def auxDef_9884 : Prop := auxDef_959 fun c C n L K _ _ v b => ∀ h, aux_sym_9732 L c h → AuxNs34 v b h → ∀ S : Set ℤ, ∃ π ∈ Algebra.adjoin ℚ {ad L K h},
  aux_sym_8736 v (b ^ C) π ∧ ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : aux_sym_3583 n K))
def auxDef_9297 : Prop := auxDef_959 fun _ C n L K _ _ v b => aux_sym_9965 L K ≤ G L K ∧ (∀ y g (k : GL (Fin n) K), aux_sym_2678 L y g → aux_sym_10576 L k.1 → aux_sym_2678 L (k.1 *ᵥ y) (k * g * k⁻¹)) ∧
  ∀ y, IsNilpotent (ad L K y) → ∃ g, aux_sym_2678 L y g ∧ aux_sym_2678 L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ b → AuxNs34 v r y → aux_sym_8736 v (b ^ C * r) (g.1 - 1)
def auxDef_14023 : Prop := auxDef_959 fun c C _ L K _ _ v b => ∀ V h r, aux_sym_9732 L c h → AuxNs34 v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ b →
  (∀ m ∈ V ⊓ lo L (-h) (-1), AuxNs34 v r m → ∃ u, aux_sym_3254 L v c V h (b ^ C * r) u ∧ u.1 *ᵥ h = h + m) ∧
  ∀ u, aux_sym_3254 L v c V h r u → u ∈ aux_sym_9965 L K ∧ aux_sym_8736 v (b ^ C * r) (u.1 - 1) ∧ aux_sym_3254 L v c V h r u⁻¹ ∧ V.map u.1.mulVecLin = V ∧
    (∀ i, ∀ y ∈ lo L (-h) i, u.1 *ᵥ y - y ∈ lo L (-h) (i - 1)) ∧ ∀ r' u', aux_sym_3254 L v c V h r' u' → u.1 *ᵥ h = u'.1 *ᵥ h → u = u'
def aux_sym_4146 : Prop := auxDef_959 fun c C n L K _ _ v b => ∀ V h r (Q : ℤ → Submodule K (aux_sym_3583 n K)) (I : Set ℤ), aux_sym_9732 L c h → AuxNs34 v b h →
  Lie.Sub L V → h ∈ V → 0 ≤ r → b ^ C * r < 1 → 0 ∈ I → (∀ i ∈ I, Q i ≤ V ∧ (∀ x ∈ Q 0, ∀ y ∈ Q i, ad L K x *ᵥ y ∈ Q i) ∧
    aux_sym_7087 v r (Q i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K (Q i)) →
  ∃ u, aux_sym_3254 L v c V h (b ^ C * r) u ∧ ∀ i ∈ I, (V ⊓ lo L h i).map u.1.mulVecLin = Q i
def aux_sym_10213 : Prop := auxDef_959 fun c C _ L K _ _ v b => ∀ V h h' r s, aux_sym_9732 L c h → AuxNs34 v b h → Lie.Sub L V → h ∈ V → 0 ≤ r → r ≤ s → s ≤ b →
  ((∀ a ∈ V, (∀ y ∈ V, ad L K a *ᵥ y = 0) → a = 0) → aux_sym_9732 L c h' → h' ∈ V → AuxNs34 v s (h' - h) → b ^ C * r < 1 →
    (∀ i, aux_sym_7087 v r (V ⊓ lo L h' i) (lo L h i) ∧ Module.finrank K ↥(V ⊓ lo L h i) ≤ Module.finrank K ↥(V ⊓ lo L h' i)) →
    ∃ u u', aux_sym_3254 L v c V h (b ^ C * r) u ∧ aux_sym_3254 L v c V (-h) (b ^ C * s) u' ∧ h' = (u * u').1 *ᵥ h) ∧
  ∀ u u', aux_sym_3254 L v c V h r u → aux_sym_3254 L v c V (-h) s u' → h' = (u * u').1 *ᵥ h →
    ∀ i, aux_sym_7087 v (b ^ C * r) (lo L h' i) (lo L h i) ∧ aux_sym_7087 v (b ^ C * r) (lo L h i) (lo L h' i)
def auxDef_7921 : Prop := ∀ n (L : MatrixSumStruct n) (K : Type) [Field K] [CharZero K] c (S : Set (aux_sym_3583 n K)), (aux_sym_9261 L K).det ≠ 0 →
  (∀ a ∈ S, aux_sym_9732 L c a ∧ ∀ b ∈ S, ad L K a *ᵥ b = 0) → S.encard ≤ ((2 * c + 1) ^ n : ℕ)
def auxDef_8984 : Prop := ∀ n (L : MatrixSumStruct n) (l : ℕ) [Fact l.Prime] (i j : ℕ), ∃ s : Finset (GL (Fin n) ℚ_[l]), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
  ∀ g ∈ G L ℚ_[l], aux_sym_5701 (aux_sym_10744 l) (l ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ aux_sym_10459 L (aux_sym_10744 l) (l ^ j)⁻¹
def subgroupDef_28 : Prop := ∀ (Z : Type) [Group Z] (K S : Subgroup Z) (t w : Z), w * t * w⁻¹ = t⁻¹ →
  (∀ z, K.relIndex (K.map (MulAut.conj z).toMonoidHom) ≠ 0) → K.relIndex S ≠ 0 → S.relIndex K ≠ 0 →
  let K₂ := K.map (MulAut.conj t).toMonoidHom
  S.relIndex K₂ ≠ 0 ∧ S.relIndex K₂ * K.relIndex S = S.relIndex K * K₂.relIndex S

section
variable {n : ℕ} (L : MatrixSumStruct n) {l : ℕ} [Fact l.Prime]
abbrev aux_sym_9710 (n l : ℕ) [Fact l.Prime] := GL (Fin n) ℚ_[l]
def aux_sym_5953 (l : ℕ) [Fact l.Prime] : Subgroup (aux_sym_9710 n l) := aux_sym_10459 L (aux_sym_10744 l) ‖(3 : ℚ_[l])‖
structure aux_sym_5268 (l : ℕ) [Fact l.Prime] (c a β : ℕ) (B : Prop) (δ w t : aux_sym_9710 n l) where
  (e₁ e : aux_sym_5046 n ℚ_[l])
  (h h' x E F : aux_sym_3583 n ℚ_[l])
  t₀ : aux_sym_9710 n l
  ok : AuxNs149 L (aux_sym_10744 l) c (l ^ β) ∧ 0 < a
  ty : aux_sym_6522 L c e h x E F B ∧ aux_sym_9732 L c h'
  aux_sym_2926 : (∀ y ∈ [h, h', x], AuxNs34 (aux_sym_10744 l) (l ^ β) y) ∧ aux_sym_8736 (aux_sym_10744 l) (l ^ β) e ∧ aux_sym_8736 (aux_sym_10744 l) (l ^ β) e₁ ∧ aux_sym_5701 (aux_sym_10744 l) (l ^ β) (t₀⁻¹ * t)
  cut : e₁ ∈ aux_sym_5619 L ℚ_[l] ∧ e₁ * e₁ = e₁ ∧ e₁ * e = e ∧ e₁ *ᵥ x = x ∧ e₁ *ᵥ h' = 0
  tt : t ∈ G L ℚ_[l] ⊓ aux_decl_411 {δ.1, w.1} ∧ (B → t = t₀) ∧ ∀ i, ∀ y ∈ wt L x i, t₀.1 *ᵥ y = (l : ℚ_[l]) ^ (a * i) • y
  ww : w ∈ G L ℚ_[l] ∧ w.1 * e = e ∧ ∀ k ∈ G L ℚ_[l], (k.1 * (1 - e₁) = 1 - e₁ → k ∈ aux_decl_371 h → k ∈ aux_decl_411 {δ.1}) ∧
    (k ∈ aux_decl_411 {δ.1} → k ∈ aux_decl_371 h ⊓ aux_decl_371 h') ∧ (B → k ∈ aux_decl_411 {w.1} ⊓ aux_decl_371 h → k ∈ aux_decl_411 {e})
variable {L} {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l} (d : aux_sym_5268 L l c a β B δ w t)
def aux_sym_5268.K' : Subgroup (aux_sym_9710 n l) := aux_sym_5953 L l ⊓ aux_sym_7328 L (aux_sym_10744 l) d.h' (l ^ a)⁻¹
def aux_sym_5268.P (C : ℕ) : Subgroup (aux_sym_9710 n l) := aux_sym_10459 L (aux_sym_10744 l) (l ^ (C * β))⁻¹ ⊓ aux_decl_411 {d.e, w.1} ⊓ aux_decl_371 (d.x - d.e *ᵥ d.x) ⊓
  aux_sym_7328 L (aux_sym_10744 l) d.h (l ^ (a + C * β))⁻¹ ⊓ aux_sym_7328 L (aux_sym_10744 l) d.h' (l ^ (a + C * β))⁻¹
variable (L)
structure aux_sym_9554 (K' P : Subgroup (aux_sym_9710 n l)) (δ w t : aux_sym_9710 n l) (e : aux_sym_5046 n ℚ_[l]) (m I J : ℕ) : Prop where
  aux_sym_5807 : K' ≤ aux_sym_5953 L l ∧ P ≤ aux_sym_5953 L l ∧ aux_sym_10459 L (aux_sym_10744 l) (l ^ m)⁻¹ ≤ K' ∧ t ∈ G L ℚ_[l] ∧ aux_sym_5701 (aux_sym_10744 l) (l ^ m) t
  aux_sym_1303 : ∃ 𝒱 : Finset (aux_sym_9710 n l ⧸ K'), 𝒱.card ≤ I ∧ (∀ k ∈ aux_sym_5953 L l ⊓ aux_decl_411 {δ.1, w.1}, ∀ o ∈ 𝒱, k • o ∈ 𝒱) ∧ ∀ k ∈ P,
    ∃ z ∈ G L ℚ_[l] ⊓ aux_decl_411 {δ.1, w.1}, ↑(z⁻¹ * k * t) ∈ 𝒱 ∧ ∃ g ∈ aux_sym_9965 L ℚ_[l], z⁻¹ * g * k * t ∈ aux_sym_5953 L l
  sp : ∃ 𝒮 : Finset (aux_sym_9710 n l), 𝒮.card = J ∧ ∀ k ∈ 𝒮, k ∈ P ∧ (∃ g ∈ aux_sym_9965 L ℚ_[l], t⁻¹ * g * k * t ∈ K') ∧
    ∀ k' ∈ 𝒮, ∀ g ∈ G L ℚ_[l], g.1 * e = e → (k' * t)⁻¹ * g * (k * t) ∈ aux_sym_5953 L l → k = k'
end
def auxDef_1665 (P : ℕ → ℕ → ∀ {n : ℕ} {L : MatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : aux_sym_9710 n l},
    aux_sym_5268 L l c a β B δ w t → Prop) : Prop := ∀ c, ∃ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ n (L : MatrixSumStruct n) (l : ℕ) [Fact l.Prime] a β B δ w t
  (d : aux_sym_5268 L l c a β B δ w t), P C C' d
def auxDef_650 : Prop := auxDef_1665 fun C _ _ L l _ c _ β _ δ w t d => ∀ k ∈ d.P C, ∃ m ∈ aux_sym_5953 L l ⊓ aux_decl_411 {δ.1, w.1}, ∃ u,
  aux_sym_3254 L (aux_sym_10744 l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u ∧ (m * u * t)⁻¹ * (k * t) ∈ d.K'
def auxDef_2849 : Prop := auxDef_1665 fun C C' _ L l _ _ a β B δ w t d => ¬ B → ∃ J, aux_sym_9554 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) 1 J ∧
  l ^ a ≤ l ^ (C' * β) * J
def auxDef_10127 : Prop := auxDef_1665 fun _ _ _ L l _ _ _ _ B δ w t _ => B → t ∈ aux_sym_9965 L ℚ_[l] ∧ ∃ s ∈ G L ℚ_[l] ⊓ aux_decl_411 {δ.1, w.1}, s * t * s⁻¹ = t⁻¹
def auxDef_12242 : Prop := auxDef_1665 fun C C' _ L l _ _ _ β B _ _ t d => B → ∀ k ∈ d.P C, ∀ g ∈ G L ℚ_[l], g.1 * d.e = d.e →
  t⁻¹ * g * k * t ∈ aux_sym_5953 L l → aux_sym_5701 (aux_sym_10744 l) (l ^ (C' * β)) (t⁻¹ * k * t)
def auxDef_4493 : Prop := auxDef_1665 fun C C' n L l _ c a β B δ w t d => B → ∀ u,
  aux_sym_3254 L (aux_sym_10744 l) c (LinearMap.range d.e.mulVecLin) (-d.h) (l ^ (C / 2 * β))⁻¹ u →
  let S := G L ℚ_[l] ⊓ aux_decl_411 {δ.1, w.1} ⊓ MulAction.stabilizer (aux_sym_9710 n l) (↑(u * t) : aux_sym_9710 n l ⧸ d.K')
  l ^ a ≤ l ^ (C' * β) * (aux_sym_5953 L l).relIndex S ∧ ∀ s ∈ S, aux_sym_5701 (aux_sym_10744 l) (l ^ (C' * β)) (t⁻¹ * s * t)
def auxDef_9279 : Prop := auxDef_1665 fun C C' _ L l _ _ a β B δ w t d => B → ∃ I J, aux_sym_9554 L d.K' (d.P C) δ w t d.e (2 * a + C' * β) I J ∧
  I * l ^ a ≤ l ^ (C' * β) * J
def auxDef_12188 : Prop := ∀ n (L : MatrixSumStruct n) (l : ℕ) [Fact l.Prime] (δ w t : aux_sym_9710 n l) e (m : ℕ), t ∈ G L ℚ_[l] ⊓ aux_decl_411 {δ.1, w.1} →
  aux_sym_5701 (aux_sym_10744 l) (l ^ m) t → (l = 3 → 0 < m) → aux_sym_9554 L (aux_sym_5953 L l) (aux_sym_10459 L (aux_sym_10744 l) (l ^ (3 * m))⁻¹) δ w t e m 1 1
def auxDef_11408 : Prop := auxDef_1665 fun C C' _ L l _ _ a β _ _ _ t d => ∀ k ∈ d.P C, (∀ k' ∈ d.P C, ∀ κ ∈ d.K', let g := (k * t) * κ * (k' * t)⁻¹
    aux_sym_5701 (aux_sym_10744 l) (l ^ (4 * a + C' * β)) g ∧ aux_sym_8736 (aux_sym_10744 l) (l ^ (C' * β)) (g.1 * (1 - d.e₁)) ∧ ∀ y ∈ lo L d.h' 0, AuxNs34 (aux_sym_10744 l) 1 y →
      ∃ y' ∈ lo L d.h' 0, AuxNs34 (aux_sym_10744 l) (l ^ (C' * β) / l ^ a) (g.1 *ᵥ y - y')) ∧
  ∀ y, ad L ℚ_[l] y * d.e = 0 → AuxNs34 (aux_sym_10744 l) 1 ((k * t)⁻¹.1 *ᵥ y) → AuxNs34 (aux_sym_10744 l) (l ^ (C' * β)) (d.t₀⁻¹.1 *ᵥ y)
end aux_sym_6671.aux_sym_6929
