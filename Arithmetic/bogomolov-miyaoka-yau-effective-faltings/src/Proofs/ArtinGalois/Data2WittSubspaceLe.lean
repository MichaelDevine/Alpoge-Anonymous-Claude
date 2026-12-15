import Proofs.ArtinGalois.Data2SumProdStruct

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem witt_subspace_le_lem_868 (n₀ n₁ : ℕ) : 2 ∈ convex_measure_le_of_zmod_lem n₀ n₁ ∧ n₀ ∈ convex_measure_le_of_zmod_lem n₀ n₁ ∧ n₁ ∈ convex_measure_le_of_zmod_lem n₀ n₁ ∧
    2 * n₀ + n₁ - 1 ∈ convex_measure_le_of_zmod_lem n₀ n₁ ∧ 2 * n₀ + n₁ + 1 ∈ convex_measure_le_of_zmod_lem n₀ n₁ := by simp [convex_measure_le_of_zmod_lem]

theorem SchemesCurvesNs262.swap {S : WittSubspaceNs8} (D : SchemesCurvesNs262 k K S) (G : Fin S.g → ∀ w, Fin (dim S.g w) → K)
    (h : ∀ ν, ∀ w ∈ convex_measure_le_of_zmod_lem S.n₀ S.n₁, G ν w = D.G ν w) (hD : D.MatrixLinearNs1792) :
    SchemesCurvesNs262.MatrixLinearNs1792 { D with G := G } ∧ SchemesCurvesNs262.abelian_heights_le_lem_14 { D with G := G } = D.abelian_heights_le_lem_14 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := witt_subspace_le_lem_868 S.n₀ S.n₁
  have hc : SchemesCurvesNs262.abelianHeightsDef_4 { D with G := G } = D.abelianHeightsDef_4 := by
    funext ν
    simp only [SchemesCurvesNs262.abelianHeightsDef_4, h ν _ h1, h ν _ h2, h ν _ h3, h ν _ h4, h ν _ h5]
  refine ⟨⟨hD.low, hD.genus, hD.branch, hD.measurableDef_6, hD.coreArithmeticDef_826, fun ν => ⟨(hD.cell ν).1, ?_, fun w hw => ?_⟩, hD.basis,
    hD.unit⟩, ?_⟩
  · rw [hc]; exact (hD.cell ν).2.1
  · show LinearRecurrenceNs4 D.X w (G ν w)
    rw [h ν w hw]; exact (hD.cell ν).2.2 w hw
  · simp only [SchemesCurvesNs262.abelian_heights_le_lem_14, hc]

theorem CombinatoricsGraphNs.artin_galois_prop_lem_2208 {I k' : Type} [Field k'] {U : Filter I} {φ : I → k → k'} (h : TensorLiouvilleNs154 U (B := fun _ => k') φ)
    (E : I → Subfield k') {S : WittSubspaceNs8} (z : CombinatoricsGraphNs k S) (hz : ∀ᶠ i in U, (z.map (φ i)).IsSumExistsPred2 (E i)) :
    z.IsSumExistsPred2 (h.tensorLiouvilleDef_18 E) :=
  ⟨fun j => hz.mono fun _ x => x.1 j, fun a j => hz.mono fun _ x => x.2.1 a j, fun j => hz.mono fun _ x => x.2.2.1 j,
    fun j => hz.mono fun _ x => x.2.2.2.1 j, fun j => hz.mono fun _ x => x.2.2.2.2.1 j,
    fun a j => hz.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hz.mono fun _ x => x.2.2.2.2.2.2.1 a j, fun ν =>
    have hν := hz.mono fun _ x => x.2.2.2.2.2.2.2 ν
    ⟨hν.mono fun _ x => x.1, fun a j => hν.mono fun _ x => x.2.1 a j,
      fun a j => ⟨hν.mono fun _ x => (x.2.2.1 a j).1, hν.mono fun _ x => (x.2.2.1 a j).2⟩,
      fun a j => hν.mono fun _ x => x.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.1 a j,
      fun a j => hν.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.2.2 a j⟩⟩

variable {g n₀ n₁ N L s : ℕ} {z : Fin 2 → K} {X : Frame k K} {b : Fin s → k} {e : ∀ w, Fin (dim g w) → K}

theorem ArtinGaloisNs22.top (h : ArtinGaloisNs22 g n₀ n₁ N L z X b e) : ArtinGaloisNs22 g n₀ n₁ N N z X b e :=
  ⟨h.low, h.genus, h.x, h.branch, h.ne, ⟨h.coreArithmeticDef_826.1.trans h.coreArithmeticDef_826.2, le_rfl⟩, h.basis⟩

theorem ArtinGaloisNs22.mono (h : ArtinGaloisNs22 g n₀ n₁ N L z X b e) {N' : ℕ} (hN : N ≤ N') : ArtinGaloisNs22 g n₀ n₁ N' L z X b e := by
  obtain ⟨j, l, l', h1, h2, h3⟩ := h.x
  refine ⟨h.low, h.genus, ⟨j, l, l', h1.trans hN, h2.trans hN, h3⟩, h.branch, h.ne, ⟨h.coreArithmeticDef_826.1, h.coreArithmeticDef_826.2.trans hN⟩,
    fun w hw => ⟨(h.basis w hw).1, ?_⟩⟩
  obtain ⟨J, h4, h5⟩ := (h.basis w hw).2
  exact ⟨J, fun j => ⟨(h4 j).1.trans ⟨hN, hN, hN⟩, (h4 j).2⟩, h5⟩

theorem ArtinGaloisNs22.card (h : ArtinGaloisNs22 g n₀ n₁ N L z X b e) : deg_ne_lem X + s ≤ N := by
  have := h.coreArithmeticDef_826.1.trans h.coreArithmeticDef_826.2
  omega

theorem artin_galois_le_lem_2206 (h : deg_ne_lem X + s ≤ N) (m : ℕ) : ConvexMeasureNs1206 X s m (N * m * N + N) ∧ ∀ L ≥ (N + 1) ^ 2, ConvexMeasureNs1206 X s 1 L := by
  have h1 : s * m * deg_ne_lem X ≤ N * m * N := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have h2 : s * deg_ne_lem X ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by unfold ConvexMeasureNs1206; omega, fun L hL => ?_⟩
  unfold ConvexMeasureNs1206
  nlinarith

def box {n : ℕ} (t : Fin (n + 1) × Fin (n + 1)) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![t.1, t.2]

theorem coeff_le_lem_132 {n : ℕ} (m : Fin 2 →₀ ℕ) (h0 : m 0 ≤ n) (h1 : m 1 ≤ n) : ∃ t : Fin (n + 1) × Fin (n + 1), box t = m :=
  ⟨(⟨m 0, by omega⟩, ⟨m 1, by omega⟩), by ext j; fin_cases j <;> simp [box]⟩

theorem coeff_le_lem_92 (hp : WittSubspaceNs2.WittSubspaceNs188) {F K : Type} [Field F] [Algebra F ArtinGaloisStruct462] [Field K] [Algebra ArtinGaloisStruct462 K] {n : ℕ}
    (C : Plane F K n) {κ : Type} [Finite κ] (μ : κ → Fin 2 →₀ ℕ) :
    0 ≤ ht (fun t => C.G.coeff (μ t)) ∧ ht (fun t => C.G.coeff (μ t)) ≤ C.H :=
  hp.part.1 _ _ _ _ fun t => by
    by_cases h : C.G.coeff (μ t) = 0
    · exact .inl h
    · exact .inr (.inr ⟨⟨μ t, MvPolynomial.mem_support_iff.mpr h⟩, rfl⟩)

theorem log_height_log_eq_zero_lem_2 (hp : WittSubspaceNs2.WittSubspaceNs188) {κ : Type} [Finite κ] (a : κ → ArtinGaloisStruct462) (t : κ) : ht ![a t] ≤ ht a :=
  (hp.part.1 _ _ a _ fun j => .inr (.inr ⟨t, by fin_cases j; rfl⟩)).2

theorem log_height_le_lem_88 (hp : WittSubspaceNs2.WittSubspaceNs188) {κ : Type} [Finite κ] (a : κ → ArtinGaloisStruct462) : 0 ≤ ht a :=
  (hp.part.1 _ _ a a fun j => .inr (.inr ⟨j, rfl⟩)).1

theorem polynomial_rings_eventually_lem_32 (C : ℝ) : ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), C ≤ i :=
  (Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop C) :)

theorem MatrixLinearNs2860.polynomial_rings_mem_lem_2 {I : Type} {U : Ultrafilter I} {k' : Type} {F : I → Type} [Field k'] [∀ i, Field (F i)]
    [∀ i, Algebra k' (F i)] {φ : I → k → k'} {Φ : ∀ i, K → F i} (h : MatrixLinearNs2860 U φ Φ) {r : ℕ} (c : Fin r → k)
    (f : Fin r → K) : ∀ᶠ i in U, Φ i (∑ j, c j • f j) = ∑ j, φ i (c j) • Φ i (f j) := by
  filter_upwards [h.hom.card_sum_eq_lem_2 Finset.univ (fun j => algebraMap k K (c j)) f,
    eventually_all.mpr fun j => h.comm (c j)] with i h1 h2
  simp only [Algebra.smul_def, h1, h2]

end Arithmetic2.Parshin.Data2
