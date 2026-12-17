import Proofs.MvPolynomial.MvpolyPolyFinrank19

noncomputable section

namespace aux_sym_5167.aux_sym_7037.NumberFieldFinrankNs8

open Module AuxNs5946 AuxNs6225 AuxNs5782
open scoped Classical

def aux_sym_1281 {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (i j u : ℕ) : k :=
  if u % 2 = 0 then aux_sym_23 r x u / x (2 * i) else aux_decl_83 1 (aux_sym_23 r x) (u / 2) / aux_decl_83 1 x j

def aux_sym_6738 {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (m n N : ℕ) (f : k) : Prop :=
  ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * aux_decl_83 1 x j = 0 ∨
    AuxNs306 N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * aux_decl_83 1 x j ^ n)) (aux_sym_1281 r x i j)

theorem aux_iff_lem_30 {k : Type} [Field k] {r : ℕ} {x : ℕ → k} {m n N : ℕ} :
    AuxNs11 r x m n N ↔ ∃ f ≠ (0 : k), aux_sym_6738 r x m n N f := Iff.rfl

section
variable {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {r : ℕ} {x : ℕ → k} {x' : ℕ → k'}

theorem aux_eq_lem_10818 (h : ∀ u < 2 * r, x' u = σ (x u)) (u : ℕ) : aux_sym_23 r x' u = σ (aux_sym_23 r x u) := by
  unfold aux_sym_23
  split_ifs with hu
  · exact h u hu
  · simp

theorem aux_eq_lem_8798 (h : ∀ u < 2 * r, x' u = σ (x u)) {j : ℕ} (hj : j ≤ 2 * r) : aux_decl_83 1 x' j = σ (aux_decl_83 1 x j) := by
  cases j with
  | zero => exact (map_one σ).symm
  | succ j => exact h j hj

theorem aux_eq_lem_3974 (h : ∀ u < 2 * r, x' u = σ (x u)) {i j : ℕ} (hi : i < r) (hj : j ≤ 2 * r) :
    aux_sym_1281 r x' i j = σ ∘ aux_sym_1281 r x i j := by
  funext u
  simp only [aux_sym_1281, Function.comp]
  split_ifs
  · rw [map_div₀, aux_eq_lem_10818 σ h, h _ (by omega)]
  · rw [map_div₀, aux_eq_lem_8798 σ h hj]
    congr 1
    cases u / 2 with
    | zero => exact (map_one σ).symm
    | succ j => exact aux_eq_lem_10818 σ h j

theorem aux_sym_8828 (hC : RingHomStruct3) (h : ∀ u < 2 * r, x' u = σ (x u)) {m n N : ℕ} {f : k} :
    aux_sym_6738 r x' m n N (σ f) ↔ aux_sym_6738 r x m n N f := by
  refine forall₂_congr fun i hi => forall₂_congr fun j hj => forall₂_congr fun l hl => ?_
  rw [aux_eq_lem_3974 σ h hi hj, aux_eq_lem_8798 σ h hj, h (2 * i) (by omega), h (2 * l + 1) (by omega), ← hC.map σ, ← map_mul,
    map_eq_zero]
  simp only [map_div₀, map_mul, map_pow]

end

theorem aux_eq_lem_8331 {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : j ≤ 2 * r) :
    aux_decl_83 1 (aux_sym_23 r x) j = aux_decl_83 1 x j := by
  cases j with
  | zero => rfl
  | succ j => exact ite_eq_left hj

theorem aux_eq_zero_lem_987 {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : 2 * r < j) :
    aux_decl_83 1 (aux_sym_23 r x) j = 0 := by
  cases j with
  | zero => omega
  | succ j => exact ite_eq_right (by omega)

theorem aux_lem_23551 (hP : AuxNs9.AuxNs1230) (ι : Type) [Finite ι] (a : ι → aux_sym_7787) : ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra E aux_sym_7787) (_ : Ext E), ∀ i, AuxStruct101 E (a i) := by
  have := Fintype.ofFinite ι
  obtain ⟨E, _, _, _, -, h⟩ := (hP.plain ℚ).2.1 (Finset.univ.image a)
  obtain ⟨T, -⟩ := hP.ext E
  exact ⟨E, _, inferInstance, _, T, fun i => h _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩

theorem aux_lem_504 (aux_sym_6786 : AuxStruct29.finrankLogSumDef) {E : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] (T : Ext E)
    {A B C : AbsoluteValue aux_sym_7787 ℝ → ℝ} {a b c p q n e : ℝ} {g : aux_sym_7787} (hg : AuxStruct101 E g)
    (hA : T.aux_sym_134 A = finrank ℚ E * a ∧ AuxStruct29.auxDef_241 T A) (hB : T.aux_sym_134 B = finrank ℚ E * b ∧ AuxStruct29.auxDef_241 T B)
    (hC : T.aux_sym_134 C = finrank ℚ E * c ∧ AuxStruct29.auxDef_241 T C)
    (h : ∀ v : AbsoluteValue aux_sym_7787 ℝ, Real.log (v g) + p * A v ≤ q * B v + n * C v + e ∧
      (IsNonarchimedean v → Real.log (v g) + p * A v ≤ q * B v + n * C v)) : p * a ≤ q * b + n * c + e := by
  obtain ⟨aux_sym_2268, s1, s2, -, aux_sym_9858⟩ := aux_sym_6786 E T
  obtain ⟨g1, g2⟩ := aux_sym_9858 g hg
  obtain ⟨a1, a2⟩ := s2 A p hA.2
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := s2 B q hB.2
  obtain ⟨c1, c2⟩ := s2 C n hC.2
  obtain ⟨l1, aux_sym_1247, -⟩ := s1 _ _ g1 a1
  obtain ⟨r1, r2, -⟩ := s1 _ _ aux_sym_8407 c1
  have := (s1 _ _ l1 r1).2.2 e (fun v => (h _).1) fun v => (h _).2 (aux_sym_2268 v)
  rw [aux_sym_1247, r2, g2, a2, aux_sym_6691, c2, hA.1, hB.1, hC.1] at this
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact le_of_mul_le_mul_left (by linarith) hd

theorem aux_sym_5700 {ι : Type} [Finite ι] (a : ι → aux_sym_7787) : 0 ≤ aux_decl_136 a :=
  div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

end aux_sym_5167.aux_sym_7037.NumberFieldFinrankNs8
