import Proofs.Measure.MeasureMvpolyTrace
import Proofs.LinearMap.LinearMapTendstoNhdsLe
import Proofs.Measure.MeasurableMeasurePrime4

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.aux_sym_3844 aux_sym_4249.AuxStruct26
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_sym_7328 AuxNs34 AuxStruct92 aux_sym_5591 aux_sym_378 aux_sym_4076 aux_sym_8265 aux_sym_4028 aux_sym_10603 aux_sym_325)
open aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4360 (AuxNs5938 measurable_le_of_nnreal_lem_2 sum_eq_of_nnreal_lem_25
  aux_eq_lem_8945 aux_eq_lem_14855 aux_eq_lem_9703 sum_eq_of_finset_lem_158)

section Sets
variable {B : Type}

private theorem i_union_le_lem_7 (P : aux_sym_5591) : P.aux_sym_2331 \ P.aux_sym_7723 = P.aux_sym_2331 ∩
    ((⋃ β : B, {ω : AuxNs34 B | P.A + P.Δ ≤ aux_sym_4028 ω β}) ∪ ⋃ β : B, {ω : AuxNs34 B | P.R ≤ (ω β).2}) := by
  ext ω
  simp only [aux_sym_5591.aux_sym_2331, aux_sym_5591.aux_sym_7723, aux_sym_5591.auxDef_3263, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hM, hg⟩
    refine ⟨hM, ?_⟩
    by_contra h
    push Not at h
    exact hg ⟨fun β => ⟨(hM β).1, h.1 β⟩, fun β => ⟨(hM β).2, h.2 β⟩⟩
  · rintro ⟨hM, h⟩
    refine ⟨hM, fun ⟨aux_sym_6589, hx⟩ => ?_⟩
    rcases h with ⟨β, hβ⟩ | ⟨β, hβ⟩
    · exact (not_le.2 (aux_sym_6589 β).2) hβ
    · exact (not_le.2 (hx β).2) hβ

private theorem aux_subset_lem_44 (P : aux_sym_5591) : (P.aux_sym_7723 : Set (AuxNs34 B)) ⊆ P.aux_sym_2331 :=
  fun _ hω β => ⟨(hω.1 β).1, (hω.2 β).1⟩
end Sets

section h_step_4445
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : aux_sym_3844.{0} (aux_sym_7328 p)} {κ : ℝ}

private theorem aux_eq_lem_10229 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) (z : B → ℤ) :
    ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, aux_sym_6360 (g S) = aux_sym_6360 S) ∧
      (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.AuxNs187 P) = X.AuxNs187 P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → AuxNs5938 X.C g {ω | c ≤ aux_sym_378 s t ω} := fun s t c h =>
    ⟨measurable_le_of_nnreal_lem_2 s t c, by rw [← X.aux_sym_6181, hg, X.fix z s t c h]⟩
  have v : ∀ β c, AuxNs5938 X.C g {ω | c ≤ aux_sym_4028 ω β} := fun β c => by
    simpa only [aux_eq_lem_14855] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β c, AuxNs5938 X.C g {ω : AuxNs34 B | c ≤ (ω β).2} := fun β c => by
    simpa only [aux_eq_lem_8945] using level 0 (Pi.single β 1) c zero_le
  have M : AuxNs5938 X.C g P.aux_sym_2331 := by
    have : P.aux_sym_2331 = ⋂ β : B, ({ω : AuxNs34 B | P.A ≤ aux_sym_4028 ω β} ∩ {ω | 0 ≤ (ω β).2}) := by
      ext ω
      simp [aux_sym_5591.aux_sym_2331]
    rw [this]
    exact .i_inter_lem fun β => (v β P.A).aux_lem_4 (x β 0)
  have K : AuxNs5938 X.C g (P.aux_sym_2331 \ P.aux_sym_7723) := by
    rw [i_union_le_lem_7]
    exact M.aux_lem_4 ((AuxNs5938.aux_lem_22 fun β => v β _).aux_lem_9 (AuxNs5938.aux_lem_22 fun β => x β _))
  exact ⟨g, len, hg, M.2, K.2⟩

private theorem eq_of_measurable_lem_17 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) {E : Set (AuxNs34 B)}
    (hE : MeasurableSet E) :
    aux_sym_6360 (X.C.cell E ⊓ X.M P) - aux_sym_6360 (X.C.cell E ⊓ X.AuxNs187 P) = (aux_sym_8265 j κ).real (E ∩ P.aux_sym_7723) := by
  have hM := P.measurable_lem_72 (B := B)
  have hK := hM.diff (P.measurable_lem_13 (B := B))
  rw [AuxStruct92.M, AuxStruct92.AuxNs187, ← X.C.measurable_fld_2 _ _ hE hM, ← X.C.measurable_fld_2 _ _ hE hK,
    aux_eq_lem_9703 X (hE.inter hM), aux_eq_lem_9703 X (hE.inter hK), Set.inter_sdiff_distrib_left,
    measureReal_sdiff (Set.inter_subset_inter_right _ (aux_subset_lem_44 P))
      (hE.inter P.measurable_lem_13)]
  ring

private theorem le_of_nnreal_lem_17 (X : AuxStruct92 p Ω j κ) (P : aux_sym_5591) (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    aux_sym_6360 (X.Y z s t c ⊓ X.M P) - aux_sym_6360 (X.Y z s t c ⊓ X.AuxNs187 P) =
      (aux_sym_8265 j κ).real ({ω | c ≤ aux_sym_378 s t ω} ∩ P.aux_sym_7723) := by
  obtain ⟨g, len, hg, hM, hK⟩ := aux_eq_lem_10229 X P z
  rw [← hg, ← hM, ← hK, ← g.map_inf, ← g.map_inf, len, len, X.aux_sym_6181]
  exact eq_of_measurable_lem_17 X P (measurable_le_of_nnreal_lem_2 s t c)
end h_step_4445

private theorem injective_of_prime_lem {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7328 p)}
    {f : M.toAuxStruct26.subalgebraDef_25} (h : IsUnit f) : Function.Injective f.1 := by
  obtain ⟨u, rfl⟩ := h
  refine Function.LeftInverse.injective (g := (↑u⁻¹ : M.toAuxStruct26.subalgebraDef_25).1) fun x => ?_
  calc (↑u⁻¹ : M.toAuxStruct26.subalgebraDef_25).1 ((u : M.toAuxStruct26.subalgebraDef_25).1 x)
      = ((↑u⁻¹ * ↑u : M.toAuxStruct26.subalgebraDef_25)).1 x := rfl
    _ = x := by rw [u.inv_mul]; rfl

theorem aux_lem_31891 : auxDef_13953 := by
  intro _ shift len aux_sym_8131 aux_sym_3399 p _ ι _ _ dep n a e σ S z T θ hT
  set b := Fintype.card (AuxNs4096.aux_sym_9450.aux_sym_384 dep)
  set P := aux_sym_161 b n a e σ
  obtain ⟨h_step_25852, h_step_9791, -⟩ := aux_sym_3399 p ι dep n a e σ S
  have hKM : S.X.AuxNs187 P ≤ S.X.M P := h_step_25852.trans h_step_9791
  have hσ : 0 < σ := by
    obtain ⟨hb1, hn1, ⟨he, -⟩, ⟨ha, -⟩, hl⟩ := S.sizes
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hb' 3)) hn')
      (by linarith)) (pow_pos he 2)) hl
  obtain ⟨π, hd⟩ := S.dist
  set f := S.Z.ϱ (S.E z)
  have inj : Function.Injective f.1 :=
    injective_of_prime_lem ((shift p ι dep S.Z.toAuxStruct160).2 _ (hd.aux_sym_3256 z))
  set U := aux_sym_325 dep T
  have hUne : U.Nonempty := by
    obtain ⟨l, hl⟩ := hT
    exact ⟨⟨(l, 0), (S.depth l).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
  set c : ℝ := U.card * P.A - θ * P.N with hc
  set H : Set (AuxNs4096.aux_sym_9450.aux_sym_384 dep → ℕ) :=
    {t | ∑ β ∈ U, (auxDef_8919 p t β - P.Δ + 6) ≤ θ * P.N}
  set Y := S.X.Y (fun β => z β.1.1) (aux_sym_4076 U) 0 c
  have hQ : (S.Z.G.aux_sym_60 H).linearMapDef_4 f ≤ S.Z.L.lift Y := by
    refine (Sub.aux_lem_23800 f).l_le (S.Z.G.aux_lem_490 fun t ht => (Sub.aux_lem_23800 f).le_u ?_)
    refine S.Z.point z U t c ?_
    have split : ∑ β ∈ U, (P.A + P.Δ - 6 - auxDef_8919 p t β) +
        ∑ β ∈ U, (auxDef_8919 p t β - P.Δ + 6) = U.card * P.A := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun _ _ => by ring, Finset.sum_const,
        nsmul_eq_mul]
    have ht' : ∑ β ∈ U, (auxDef_8919 p t β - P.Δ + 6) ≤ θ * P.N := ht
    linarith
  have h_step_5914 : S.Z.L.lift Y ≤ S.Z.L.lift (aux_sym_2394 S.X.toAuxStruct92 P (.t z T θ)) := by
    rw [← S.Z.L.fld_2696 Y]
    exact S.Z.L.mono (sup_le_sup (inf_comm _ _).le h_step_25852)
  simp only [AuxNs1353.aux_decl_200, aux_sym_2394]
  refine ⟨sup_le (hQ.trans h_step_5914) (S.Z.L.mono le_sup_right), ?_⟩
  have two := ((len p _ (aux_sym_10603 dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toAuxStruct92 P S.Z.G (auxDef_8919 p)
    S.Z.L (Y ⊓ S.X.M P ⊔ S.X.AuxNs187 P) (S.X.AuxStruct4 P) (sup_le inf_le_right hKM)).1 le_sup_right h_step_25852 h_step_9791).2
  have join : Y ⊓ S.X.M P ⊔ S.X.AuxNs187 P ⊔ S.X.AuxStruct4 P = S.X.M P ⊓ Y ⊔ S.X.AuxStruct4 P := by
    rw [sup_assoc, sup_eq_right.2 h_step_25852, inf_comm]
  rw [join, S.Z.L.fld_2696] at two
  have h_step_37146 := (S.Z.L.length Y).2
  have h_step_3296 := le_of_nnreal_lem_17 S.X.toAuxStruct92 P (fun β => z β.1.1) (aux_sym_4076 U) 0 c
  set E' := {ω : AuxNs34 (AuxNs4096.aux_sym_9450.aux_sym_384 dep) | c + 9 * U.card ≤ aux_sym_378 (aux_sym_4076 U) 0 ω}
  have mE' : MeasurableSet E' := measurable_le_of_nnreal_lem_2 _ _ _
  have h_step_28587 := (S.Z.L.length (S.X.C.cell E')).1
  have h_step_44913 := eq_of_measurable_lem_17 S.X.toAuxStruct92 P mE'
  have aux_sym_10018 : ∀ ω : AuxNs34 (AuxNs4096.aux_sym_9450.aux_sym_384 dep), aux_sym_378 (aux_sym_4076 U) 0 ω = ∑ β ∈ U, (ω β).1 :=
    fun ω => by rw [sum_eq_of_nnreal_lem_25, sum_eq_of_finset_lem_158]
  have hsub : S.Z.L.lift (S.X.C.cell E') ≤ S.Z.G.aux_sym_60 H := by
    refine (S.Z.L.lift_le E' mE').trans (S.Z.G.aux_le_lem_365 fun t ht _ => ?_)
    obtain ⟨ω, ⟨hω, -⟩, h_step_18966⟩ := ht
    have aux_sym_8385 : c + 9 * U.card ≤ ∑ β ∈ U, (ω β).1 := by rw [← aux_sym_10018]; exact hω
    have aux_sym_805 : ∀ β ∈ U, auxDef_8919 p t β - P.Δ + 6 ≤ P.A + 9 - (ω β).1 := fun β _ => by
      have := (abs_le.1 (h_step_18966 β)).1
      simp only [aux_sym_5591.y] at this
      linarith
    have total := Finset.sum_le_sum aux_sym_805
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at total
    change ∑ β ∈ U, (auxDef_8919 p t β - P.Δ + 6) ≤ θ * P.N
    linarith
  have h_step_10468 : aux_sym_6360 ((S.Z.G.aux_sym_60 H).linearMapDef_4 f) = aux_sym_6360 (S.Z.G.aux_sym_60 H) :=
    AuxNs6302.aux_eq_lem_5969 inj _
  have h_step_26224 := aux_le_lem_1915 hsub
  have h_step_35699 := aux_sym_8131 _ (aux_sym_10603 dep) σ c (9 * U.card) U hσ (by positivity) hUne
  have cover : {ω | c ≤ aux_sym_378 (aux_sym_4076 U) 0 ω} ∩ P.aux_sym_7723 ⊆ (E' ∩ P.aux_sym_7723) ∪
      {ω | c ≤ ∑ β ∈ U, (ω β).1 ∧ ∑ β ∈ U, (ω β).1 ≤ c + 9 * U.card} := by
    rintro ω ⟨hω, hg⟩
    by_cases deep : c + 9 * U.card ≤ aux_sym_378 (aux_sym_4076 U) 0 ω
    · exact .inl ⟨deep, hg⟩
    · have h_step_22505 : c ≤ aux_sym_378 (aux_sym_4076 U) 0 ω := hω
      rw [aux_sym_10018] at h_step_22505 deep
      exact .inr ⟨h_step_22505, (not_le.1 deep).le⟩
  have mass := (measureReal_mono (μ := aux_sym_8265 (aux_sym_10603 dep) (σ ^ 2)) cover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have aux_sym_9805 := AuxStruct315.aux_le_lem_7259 (S.Z.L.lift (S.X.M P ⊓ Y ⊔ S.X.AuxStruct4 P))
    (S.Z.L.lift Y ⊔ S.Z.L.lift (S.X.AuxStruct4 P)) ((S.Z.G.aux_sym_60 H).linearMapDef_4 f ⊔ S.Z.L.lift (S.X.AuxStruct4 P))
  have sup := AuxStruct315.aux_le_lem_7067 (S.Z.L.lift Y) ((S.Z.G.aux_sym_60 H).linearMapDef_4 f) (S.Z.L.lift (S.X.AuxStruct4 P))
  have h_step_50262 : AuxStruct315.rel (S.Z.L.lift Y) ((S.Z.G.aux_sym_60 H).linearMapDef_4 f) =
      aux_sym_6360 (S.Z.L.lift Y) - aux_sym_6360 ((S.Z.G.aux_sym_60 H).linearMapDef_4 f) := by
    rw [AuxStruct315.rel, inf_eq_right.2 hQ]
    rfl
  have card : (U.card : ℝ) ≤ b := Nat.cast_le.2 (Finset.card_le_univ U)
  have bound : 2 / 5 * (9 * U.card) / σ + 3 * (1 / (4 * σ)) ≤ (18 / 5 * b + 3 / 4) / σ := by
    rw [show 2 / 5 * (9 * (U.card : ℝ)) / σ + 3 * (1 / (4 * σ)) = (18 / 5 * U.card + 3 / 4) / σ by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  linarith

end aux_sym_5167.AuxNs6095
