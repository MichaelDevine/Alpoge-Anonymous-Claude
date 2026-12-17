module

public import Proofs.Measure.MeasureMatrixTendstoLe8
public import Proofs.Measure.MeasureTendstoEventually19

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs5059
universe u
variable {R : Type} [CommRing R] {I : Type} (𝒰 : Ultrafilter I) (M : I → AuxStruct318.{u} R)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tendsto_nhds_of_ennreal_lem (f : I → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (limUnder (𝒰 : Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map f).le_nhds_lim⟩

def filterEnnrealNnrealDef (A B : (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Sub ι) : ℝ≥0∞ :=
  limUnder (𝒰 : Filter I) fun i => (M i).rel (AuxStruct26.auxDef_8670 A i) (AuxStruct26.auxDef_8670 B i)

theorem tendsto_nhds_lem_45 (S T : ∀ i, (M i).toAuxStruct26.Sub ι) :
    Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (filterEnnrealNnrealDef 𝒰 M (AuxStruct26.submoduleLinearMapComapDef_3 S) (AuxStruct26.submoduleLinearMapComapDef_3 T))) := by
  simpa only [filterEnnrealNnrealDef, AuxStruct26.aux_eq_lem_2973] using tendsto_nhds_of_ennreal_lem 𝒰 fun i => (M i).rel (S i) (T i)

private theorem eq_of_tendsto_nhds_lem_5 {A B : (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Sub ι} {a : ℝ≥0∞}
    (h : Tendsto (fun i => (M i).rel (AuxStruct26.auxDef_8670 A i) (AuxStruct26.auxDef_8670 B i)) 𝒰 (𝓝 a)) :
    filterEnnrealNnrealDef 𝒰 M A B = a :=
  tendsto_nhds_unique (tendsto_nhds_of_ennreal_lem 𝒰 _) h

private theorem aux_lem_23831 {A B : (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Sub ι} (h : A ≤ B) :
    AuxStruct26.auxDef_8670 A ≤ AuxStruct26.auxDef_8670 B :=
  AuxStruct26.aux_iff_lem_490.1 (by rwa [AuxStruct26.aux_eq_lem_7597, AuxStruct26.aux_eq_lem_7597])

theorem aux_lem_18697 : MatrixEnnrealNnrealStruct (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26) (filterEnnrealNnrealDef 𝒰 M) where
  aux_sym_7315 h := eq_of_tendsto_nhds_lem_5 𝒰 M <| tendsto_const_nhds.congr fun i =>
    ((M i).aux_sym_7315 (aux_lem_23831 M h i)).symm
  fld_2898 A B := by
    rw [← AuxStruct26.aux_eq_lem_7597 A, ← AuxStruct26.aux_eq_lem_7597 B, ← AuxStruct26.aux_eq_lem_10084]
    simp only [filterEnnrealNnrealDef, AuxStruct26.aux_eq_lem_2973, Pi.inf_apply, AuxStruct318.fld_2898]
  rel_add hCB hBA := eq_of_tendsto_nhds_lem_5 𝒰 M <| ((tendsto_nhds_of_ennreal_lem 𝒰 _).add (tendsto_nhds_of_ennreal_lem 𝒰 _)).congr
    fun i => ((M i).rel_add (aux_lem_23831 M hCB i) (aux_lem_23831 M hBA i)).symm
  rel_map t A B := by
    rw [← AuxStruct26.aux_eq_lem_7597 A, ← AuxStruct26.aux_eq_lem_7597 B, ← AuxStruct26.eq_of_matrix_lem_442, ← AuxStruct26.eq_of_matrix_lem_751, ← AuxStruct26.aux_eq_lem_9237]
    simp only [filterEnnrealNnrealDef, AuxStruct26.aux_eq_lem_2973, Pi.sup_apply, AuxStruct318.rel_map]

abbrev pre : AuxStruct318.{u} R :=
  AuxStruct318.aux_decl_157 (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26) (filterEnnrealNnrealDef 𝒰 M) (aux_lem_18697 𝒰 M)

def sym (N : AuxStruct318.{u} R) (A B : N.toAuxStruct26.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem aux_le_lem_6334 (N : AuxStruct318.{u} R) (A B C : N.toAuxStruct26.Sub ι) :
    sym N A C ≤ sym N A B + sym N B C := by
  unfold sym
  exact (add_le_add (N.aux_le_lem_7259 A B C) (N.aux_le_lem_7259 C B A)).trans_eq (by ring)

theorem tendsto_nhds_lem_98 (S T : ∀ i, (M i).toAuxStruct26.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰
      (𝓝 (sym (pre 𝒰 M) (AuxStruct26.submoduleLinearMapComapDef_3 S) (AuxStruct26.submoduleLinearMapComapDef_3 T))) :=
  (tendsto_nhds_lem_45 𝒰 M S T).add (tendsto_nhds_lem_45 𝒰 M T S)

theorem le_of_tendsto_nhds_lem_11 {N : AuxStruct318.{u} R} {T : ℕ → N.toAuxStruct26.Sub ι} {B : N.toAuxStruct26.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ :=
  ge_of_tendsto (by simpa using (tendsto_const_nhds (x := δ)).add hB) <| eventually_atTop.2
    ⟨j, fun n hn => (aux_le_lem_6334 N _ (T n) _).trans (add_le_add_left (h n hn) _)⟩

theorem le_of_tendsto_nhds_lem_18 {N : AuxStruct318.{u} R} (T : ℕ → N.toAuxStruct26.Sub ι) {δ : ℕ → ℝ≥0∞}
    (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.AuxNs416) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    obtain ⟨B, hB⟩ := (hm rfl).aux_lem_21994 T fun ε hε => by
      obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds hε))
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with hab | hab
      · exact le_self_add.trans ((h b (ENat.natCast_lt_top b) a hab).trans (hk a ha).le)
      · exact le_add_self.trans ((h a (ENat.natCast_lt_top a) b hab).trans (hk b hb).le)
    exact ⟨B, fun j _ => le_of_tendsto_nhds_lem_11 hB fun n hn => h n (ENat.natCast_lt_top n) j hn⟩
  | coe k =>
    refine ⟨T (k - 1), fun j hj => ?_⟩
    rw [Nat.cast_lt] at hj
    exact h _ (Nat.cast_lt.2 (by omega)) j (by omega)

theorem le_of_tendsto_nhds_lem_7
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).AuxNs416)
    (S : ℕ → ∀ i, (M i).toAuxStruct26.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (AuxStruct26.submoduleLinearMapComapDef_3 (S j)) (AuxStruct26.submoduleLinearMapComapDef_3 (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (AuxStruct26.submoduleLinearMapComapDef_3 (S j)) B ≤ δ j := by
  obtain ⟨s, hs, aux_sym_9897⟩ := hc
  have hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I),
      i ∈ s n ∧ ∀ j ∈ Set.Iic n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    Filter.Eventually.and (hs n) <| (Set.finite_Iic n).eventually_all.2 fun j hj =>
      ((tendsto_nhds_lem_98 𝒰 M (S j) (S n)).eventually (gt_mem_nhds (h n j hj))).mono fun _ => le_of_lt
  obtain ⟨m, hm1, aux_sym_3668⟩ := eventually_filter_le_lem_102 𝒰 _ hp
  choose B hB using fun i => le_of_tendsto_nhds_lem_18 (fun n => S n i) hδ (m i)
    (fun htop => aux_sym_9897 i fun n => (aux_sym_3668 i n (htop ▸ ENat.natCast_lt_top n)).1)
    (fun n hn j hj => (aux_sym_3668 i n hn).2 j hj)
  exact ⟨AuxStruct26.submoduleLinearMapComapDef_3 B, fun j => le_of_tendsto (tendsto_nhds_lem_98 𝒰 M (S j) B) <|
    (hm1 (j + 1)).mono fun i hi => hB i j ((Nat.cast_lt.2 (Nat.lt_add_one j)).trans_le hi)⟩

theorem of_tendsto_nhds_lem_24 {N : AuxStruct318.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.toAuxStruct26.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.AuxNs416 := by
  refine AuxStruct318.of_tendsto_nhds_lem_20 fun ι _ A hA => ?_
  choose ε hε0 hεδ using fun j => exists_between (pos j)
  choose k hk using fun j => hA _ (ENNReal.half_pos (hε0 j).ne')
  have hsym : ∀ j a b, k j ≤ a → k j ≤ b → sym N (A a) (A b) < δ j := fun j a b ha hb =>
    (add_le_add (hk j a ha b hb) (hk j b hb a ha)).trans_lt
      ((ENNReal.add_halves _).trans_lt (hεδ j))
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ j n, j ≤ n → k j ≤ K n :=
    ⟨fun n => (Finset.range (n + 1)).sup k,
      fun j n hjn => Finset.le_sup (f := k) (Finset.mem_range.2 (by omega))⟩
  obtain ⟨B, hB⟩ := h ι (fun n => A (K n)) fun n j hjn => hsym j _ _ (hK j j le_rfl) (hK j n hjn)
  refine ⟨B, ENNReal.tendsto_nhds_zero.2 fun e he => ?_⟩
  obtain ⟨j, hj⟩ := ((hδ.add hδ).eventually (gt_mem_nhds (by rwa [add_zero]))).exists
  exact eventually_atTop.2 ⟨k j, fun n hn => (aux_le_lem_6334 N _ (A (K j)) _).trans
    ((add_le_add (hsym j n (K j) hn (hK j j le_rfl)).le (hB j)).trans hj.le)⟩

theorem aux_lem_13907
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).AuxNs416) :
    (pre 𝒰 M).AuxNs416 :=
  of_tendsto_nhds_lem_24 ENNReal.tendsto_inv_nat_nhds_zero (fun j => by simp) fun ι _ A hA => by
    simpa only [AuxStruct26.aux_eq_lem_7597] using le_of_tendsto_nhds_lem_7 𝒰 M hc (fun n => AuxStruct26.auxDef_8670 (A n))
      ENNReal.tendsto_inv_nat_nhds_zero (by simpa only [AuxStruct26.aux_eq_lem_7597] using hA)

theorem aux_lem_6750
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).AuxNs416) :
    ∃ (N : AuxStruct328.{u} R) (φ : (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Hom N.toAuxStruct26),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toAuxStruct26.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (AuxStruct26.submoduleLinearMapComapDef_3 S)) (φ.app ι (AuxStruct26.submoduleLinearMapComapDef_3 T)))) := by
  obtain ⟨N, φ, hs, hr⟩ := AuxStruct318.aux_lem_6750 (pre 𝒰 M) (aux_lem_13907 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => hr ι _ _ ▸ tendsto_nhds_lem_45 𝒰 M S T⟩

end aux_sym_4249.AuxNs5059
