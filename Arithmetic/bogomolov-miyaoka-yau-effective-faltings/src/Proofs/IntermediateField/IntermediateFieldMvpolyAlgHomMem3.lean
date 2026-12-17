import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem aux_lem_21222 (n₀ n₁ : ℕ) : 2 ∈ aux_decl_303 n₀ n₁ ∧ n₀ ∈ aux_decl_303 n₀ n₁ ∧ n₁ ∈ aux_decl_303 n₀ n₁ ∧
    2 * n₀ + n₁ - 1 ∈ aux_decl_303 n₀ n₁ ∧ 2 * n₀ + n₁ + 1 ∈ aux_decl_303 n₀ n₁ := by simp [aux_decl_303]

theorem aux_sym_2482.swap {S : AuxNs38} (D : aux_sym_2482 k K S) (G : Fin S.g → ∀ w, Fin (dim S.g w) → K)
    (h : ∀ ν, ∀ w ∈ aux_decl_303 S.n₀ S.n₁, G ν w = D.G ν w) (hD : D.aux_sym_7050) :
    aux_sym_2482.aux_sym_7050 { D with G := G } ∧ aux_sym_2482.aux_sym_373 { D with G := G } = D.aux_sym_373 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := aux_lem_21222 S.n₀ S.n₁
  have hc : aux_sym_2482.aux_decl_164 { D with G := G } = D.aux_decl_164 := by
    funext ν
    simp only [aux_sym_2482.aux_decl_164, h ν _ h1, h ν _ h2, h ν _ h3, h ν _ h4, h ν _ h5]
  refine ⟨⟨hD.low, hD.aux_sym_2928, hD.branch, hD.aux_sym_7090, hD.aux_sym_3124, fun ν => ⟨(hD.cell ν).1, ?_, fun w hw => ?_⟩, hD.basis,
    hD.unit⟩, ?_⟩
  · rw [hc]; exact (hD.cell ν).2.1
  · show AuxNs146 D.X w (G ν w)
    rw [h ν w hw]; exact (hD.cell ν).2.2 w hw
  · simp only [aux_sym_2482.aux_sym_373, hc]

theorem aux_sym_25.of_eventually_lem_7 {I k' : Type} [Field k'] {U : Filter I} {φ : I → k → k'} (h : AuxNs5148 U (B := fun _ => k') φ)
    (E : I → Subfield k') {S : AuxNs38} (z : aux_sym_25 k S) (hz : ∀ᶠ i in U, (z.map (φ i)).auxDef_76 (E i)) :
    z.auxDef_76 (h.subfieldEventuallyDef E) :=
  ⟨fun j => hz.mono fun _ x => x.1 j, fun a j => hz.mono fun _ x => x.2.1 a j, fun j => hz.mono fun _ x => x.2.2.1 j,
    fun j => hz.mono fun _ x => x.2.2.2.1 j, fun j => hz.mono fun _ x => x.2.2.2.2.1 j,
    fun a j => hz.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hz.mono fun _ x => x.2.2.2.2.2.2.1 a j, fun ν =>
    have hν := hz.mono fun _ x => x.2.2.2.2.2.2.2 ν
    ⟨hν.mono fun _ x => x.1, fun a j => hν.mono fun _ x => x.2.1 a j,
      fun a j => ⟨hν.mono fun _ x => (x.2.2.1 a j).1, hν.mono fun _ x => (x.2.2.1 a j).2⟩,
      fun a j => hν.mono fun _ x => x.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.1 a j,
      fun a j => hν.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.2.2 a j⟩⟩

variable {g n₀ n₁ N L s : ℕ} {z : Fin 2 → K} {X : Frame k K} {b : Fin s → k} {e : ∀ w, Fin (dim g w) → K}

theorem AuxNs177.top (h : AuxNs177 g n₀ n₁ N L z X b e) : AuxNs177 g n₀ n₁ N N z X b e :=
  ⟨h.low, h.aux_sym_2928, h.x, h.branch, h.ne, ⟨h.aux_sym_3124.1.trans h.aux_sym_3124.2, le_rfl⟩, h.basis⟩

theorem AuxNs177.mono (h : AuxNs177 g n₀ n₁ N L z X b e) {N' : ℕ} (hN : N ≤ N') : AuxNs177 g n₀ n₁ N' L z X b e := by
  obtain ⟨j, l, l', h1, h2, h3⟩ := h.x
  refine ⟨h.low, h.aux_sym_2928, ⟨j, l, l', h1.trans hN, h2.trans hN, h3⟩, h.branch, h.ne, ⟨h.aux_sym_3124.1, h.aux_sym_3124.2.trans hN⟩,
    fun w hw => ⟨(h.basis w hw).1, ?_⟩⟩
  obtain ⟨J, h4, h5⟩ := (h.basis w hw).2
  exact ⟨J, fun j => ⟨(h4 j).1.trans ⟨hN, hN, hN⟩, (h4 j).2⟩, h5⟩

theorem AuxNs177.card (h : AuxNs177 g n₀ n₁ N L z X b e) : aux_sym_377 X + s ≤ N := by
  have := h.aux_sym_3124.1.trans h.aux_sym_3124.2
  omega

theorem aux_lem_19692 (h : aux_sym_377 X + s ≤ N) (m : ℕ) : AuxNs3805 X s m (N * m * N + N) ∧ ∀ L ≥ (N + 1) ^ 2, AuxNs3805 X s 1 L := by
  have h1 : s * m * aux_sym_377 X ≤ N * m * N := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have h2 : s * aux_sym_377 X ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by unfold AuxNs3805; omega, fun L hL => ?_⟩
  unfold AuxNs3805
  nlinarith

def box {n : ℕ} (t : Fin (n + 1) × Fin (n + 1)) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![t.1, t.2]

theorem aux_eq_lem_11249 {n : ℕ} (m : Fin 2 →₀ ℕ) (h0 : m 0 ≤ n) (h1 : m 1 ≤ n) : ∃ t : Fin (n + 1) × Fin (n + 1), box t = m :=
  ⟨(⟨m 0, by omega⟩, ⟨m 1, by omega⟩), by ext j; fin_cases j <;> simp [box]⟩

theorem coeff_le_lem_28 (hp : AuxNs9.AuxNs1230) {F K : Type} [Field F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] {n : ℕ}
    (C : AuxNs1909 F K n) {κ : Type} [Finite κ] (μ : κ → Fin 2 →₀ ℕ) :
    0 ≤ ht (fun t => C.G.coeff (μ t)) ∧ ht (fun t => C.G.coeff (μ t)) ≤ C.H :=
  hp.part.1 _ _ _ _ fun t => by
    by_cases h : C.G.coeff (μ t) = 0
    · exact .inl h
    · exact .inr (.inr ⟨⟨μ t, MvPolynomial.mem_support_iff.mpr h⟩, rfl⟩)

theorem aux_sym_7452 (hp : AuxNs9.AuxNs1230) {κ : Type} [Finite κ] (a : κ → aux_sym_7787) (t : κ) : ht ![a t] ≤ ht a :=
  (hp.part.1 _ _ a _ fun j => .inr (.inr ⟨t, by fin_cases j; rfl⟩)).2

theorem aux_sym_6339 (hp : AuxNs9.AuxNs1230) {κ : Type} [Finite κ] (a : κ → aux_sym_7787) : 0 ≤ ht a :=
  (hp.part.1 _ _ a a fun j => .inr (.inr ⟨j, rfl⟩)).1

theorem aux_lem_13779 (C : ℝ) : ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), C ≤ i :=
  (Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop C) :)

theorem AuxNs6770.aux_sym_113 {I : Type} {U : Ultrafilter I} {k' : Type} {F : I → Type} [Field k'] [∀ i, Field (F i)]
    [∀ i, Algebra k' (F i)] {φ : I → k → k'} {Φ : ∀ i, K → F i} (h : AuxNs6770 U φ Φ) {r : ℕ} (c : Fin r → k)
    (f : Fin r → K) : ∀ᶠ i in U, Φ i (∑ j, c j • f j) = ∑ j, φ i (c j) • Φ i (f j) := by
  filter_upwards [h.hom.sum_lem_6 Finset.univ (fun j => algebraMap k K (c j)) f,
    eventually_all.mpr fun j => h.comm (c j)] with i h1 h2
  simp only [Algebra.smul_def, h1, h2]

end aux_sym_5167.AuxNs6225.AuxStruct29
