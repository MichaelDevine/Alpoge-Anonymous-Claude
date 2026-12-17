module

public import Proofs.Measure.MeasureMatrixTendstoLe4
public import Proofs.Measure.MeasureTendstoEventually12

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
  rw [filterEnnrealNnrealDef, AuxStruct26.aux_eq_lem_2973, AuxStruct26.aux_eq_lem_2973]
  exact tendsto_nhds_of_ennreal_lem 𝒰 _

theorem aux_lem_18697 : MatrixEnnrealNnrealStruct (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26) (filterEnnrealNnrealDef 𝒰 M) where
  aux_sym_7315 {ι _ A B} h := by
    obtain ⟨S, rfl⟩ := AuxStruct26.aux_bijective_lem_43.2 A
    obtain ⟨T, rfl⟩ := AuxStruct26.aux_bijective_lem_43.2 B
    refine tendsto_nhds_unique (tendsto_nhds_lem_45 𝒰 M S T) ?_
    simp only [fun i => (M i).aux_sym_7315 (AuxStruct26.aux_iff_lem_490.1 h i), tendsto_const_nhds]
  fld_2898 {ι _} A B := by
    obtain ⟨S, rfl⟩ := AuxStruct26.aux_bijective_lem_43.2 A
    obtain ⟨T, rfl⟩ := AuxStruct26.aux_bijective_lem_43.2 B
    rw [← AuxStruct26.aux_eq_lem_10084]
    refine tendsto_nhds_unique (tendsto_nhds_lem_45 𝒰 M S (S ⊓ T)) ?_
    simpa only [Pi.inf_apply, AuxStruct318.fld_2898] using tendsto_nhds_lem_45 𝒰 M S T
  rel_add {ι _ A B C} h h' := by
    obtain ⟨S, rfl⟩ := AuxStruct26.aux_bijective_lem_43.2 A
    obtain ⟨T, rfl⟩ := AuxStruct26.aux_bijective_lem_43.2 B
    obtain ⟨V, rfl⟩ := AuxStruct26.aux_bijective_lem_43.2 C
    refine tendsto_nhds_unique (tendsto_nhds_lem_45 𝒰 M S V) ?_
    simpa only [fun i => (M i).rel_add (AuxStruct26.aux_iff_lem_490.1 h i) (AuxStruct26.aux_iff_lem_490.1 h' i)] using
      (tendsto_nhds_lem_45 𝒰 M S T).add (tendsto_nhds_lem_45 𝒰 M T V)
  rel_map {ι κ _ _} t A B := by
    obtain ⟨S, rfl⟩ := AuxStruct26.aux_bijective_lem_43.2 A
    obtain ⟨T, rfl⟩ := AuxStruct26.aux_bijective_lem_43.2 B
    rw [← AuxStruct26.eq_of_matrix_lem_442, ← AuxStruct26.aux_eq_lem_9237, ← AuxStruct26.eq_of_matrix_lem_751]
    refine tendsto_nhds_unique (tendsto_nhds_lem_45 𝒰 M _ T) ?_
    simpa only [Pi.sup_apply, AuxStruct318.rel_map] using tendsto_nhds_lem_45 𝒰 M S fun i => (T i).aux_sym_254 t

abbrev pre : AuxStruct318.{u} R := AuxStruct318.aux_decl_157 (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26) (filterEnnrealNnrealDef 𝒰 M) (aux_lem_18697 𝒰 M)

def sym (N : AuxStruct318.{u} R) (A B : N.toAuxStruct26.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem aux_le_lem_6334 (N : AuxStruct318.{u} R) (A B C : N.toAuxStruct26.Sub ι) : sym N A C ≤ sym N A B + sym N B C := by
  rw [sym, sym, sym, add_add_add_comm, add_comm (N.rel B A)]
  exact add_le_add (N.aux_le_lem_7259 A B C) (N.aux_le_lem_7259 C B A)

theorem tendsto_nhds_lem_98 (S T : ∀ i, (M i).toAuxStruct26.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰 (𝓝 (sym (pre 𝒰 M) (AuxStruct26.submoduleLinearMapComapDef_3 S) (AuxStruct26.submoduleLinearMapComapDef_3 T))) :=
  (tendsto_nhds_lem_45 𝒰 M S T).add (tendsto_nhds_lem_45 𝒰 M T S)

theorem le_of_tendsto_nhds_lem_11 {N : AuxStruct318.{u} R} {T : ℕ → N.toAuxStruct26.Sub ι} {B : N.toAuxStruct26.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ := by
  refine ge_of_tendsto (x := atTop) (f := fun n => δ + sym N (T n) B) (by simpa using hB.const_add δ) ?_
  exact (eventually_ge_atTop j).mono fun n hn => (aux_le_lem_6334 N _ _ _).trans (add_le_add (h n hn) le_rfl)

theorem le_of_tendsto_nhds_lem_18 {N : AuxStruct318.{u} R} (T : ℕ → N.toAuxStruct26.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.AuxNs416) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    have tail : ∀ j, ∀ n ≥ j, sym N (T j) (T n) ≤ δ j := fun j n hn => h n (ENat.natCast_lt_top n) j hn
    obtain ⟨B, hB⟩ := (hm rfl).aux_lem_21994 T fun ε hε => by
      obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.1 hδ) ε hε
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with l | l
      · exact (le_self_add.trans (tail a b l)).trans (hk a ha)
      · exact (le_add_self.trans (tail b a l)).trans (hk b hb)
    exact ⟨B, fun j _ => le_of_tendsto_nhds_lem_11 hB (tail j)⟩
  | coe m =>
    refine ⟨T (m - 1), fun j hj => ?_⟩
    have hj' : j < m := by exact_mod_cast hj
    exact h (m - 1) (by exact_mod_cast (by omega : m - 1 < m)) j (by omega)

theorem le_of_tendsto_nhds_lem_7 (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).AuxNs416)
    (S : ℕ → ∀ i, (M i).toAuxStruct26.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (AuxStruct26.submoduleLinearMapComapDef_3 (S j)) (AuxStruct26.submoduleLinearMapComapDef_3 (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (AuxStruct26.submoduleLinearMapComapDef_3 (S j)) B ≤ δ j := by
  obtain ⟨s, hs, hc⟩ := hc
  have aux_sym_3679 : ∀ n, ∀ᶠ i in (𝒰 : Filter I), ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    (Set.finite_le_nat n).eventually_all.2 fun j hj =>
      ((tendsto_nhds_lem_98 𝒰 M (S j) (S n)).eventually_lt_const (h n j hj)).mono fun _ => le_of_lt
  obtain ⟨m, hm, hp⟩ := eventually_filter_le_lem_102 𝒰 (fun n i => i ∈ s n ∧ ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j)
    fun n => Eventually.and (hs n) (aux_sym_3679 n)
  choose B hB using fun i => le_of_tendsto_nhds_lem_18 (fun n => S n i) hδ (m i)
    (fun e => hc i fun n => (hp i n (e ▸ ENat.natCast_lt_top n)).1) fun n hn => (hp i n hn).2
  refine ⟨AuxStruct26.submoduleLinearMapComapDef_3 B, fun j => le_of_tendsto (tendsto_nhds_lem_98 𝒰 M (S j) B) ?_⟩
  exact (hm (j + 1)).mono fun i hi => hB i j (lt_of_lt_of_le (by exact_mod_cast j.lt_succ_self) hi)

theorem of_tendsto_nhds_lem_24 {N : AuxStruct318.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0)) (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.toAuxStruct26.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.AuxNs416 := by
  refine AuxStruct318.of_tendsto_nhds_lem_20 fun ι _ A hA => ?_
  have aux_sym_3169 : ∀ j, ∃ k, ∀ a ≥ k, ∀ b ≥ k, sym N (A a) (A b) < δ j := fun j => by
    obtain ⟨ε, h₀, h₁⟩ := exists_between (pos j)
    obtain ⟨k, hk⟩ := hA (ε / 2) (ENNReal.half_pos h₀.ne')
    refine ⟨k, fun a ha b hb => lt_of_le_of_lt ?_ h₁⟩
    exact (add_le_add (hk a ha b hb) (hk b hb a ha)).trans_eq (ENNReal.add_halves ε)
  choose k₀ hk₀ using aux_sym_3169
  have h_step_47065 : ∀ {j n}, j ≤ n → k₀ j ≤ partialSups k₀ n := fun l => le_partialSups_of_le k₀ l
  obtain ⟨B, hB⟩ := h ι (fun n => A (partialSups k₀ n)) fun n j l => hk₀ j _ (h_step_47065 le_rfl) _ (h_step_47065 l)
  refine ⟨B, ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := ENNReal.tendsto_atTop_zero.1 hδ (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨k₀ j, fun n hn => (aux_le_lem_6334 N _ (A (partialSups k₀ j)) B).trans ?_⟩
  refine le_trans (add_le_add (hk₀ j _ hn _ (h_step_47065 le_rfl)).le (hB j)) ?_
  exact (add_le_add (hj j le_rfl) (hj j le_rfl)).trans_eq (ENNReal.add_halves ε)

theorem aux_lem_13907 (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).AuxNs416) :
    (pre 𝒰 M).AuxNs416 := by
  refine of_tendsto_nhds_lem_24 ENNReal.tendsto_inv_nat_nhds_zero (fun j => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j))
    fun ι _ A hA => ?_
  choose S hS using fun n => AuxStruct26.aux_bijective_lem_43.2 (A n)
  obtain rfl : A = fun n => AuxStruct26.submoduleLinearMapComapDef_3 (S n) := funext fun n => (hS n).symm
  exact le_of_tendsto_nhds_lem_7 𝒰 M hc S ENNReal.tendsto_inv_nat_nhds_zero hA

theorem aux_lem_6750 (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).AuxNs416) :
    ∃ (N : AuxStruct328.{u} R) (φ : (AuxStruct26.aux_decl_151 fun i => (M i).toAuxStruct26).Hom N.toAuxStruct26), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toAuxStruct26.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (AuxStruct26.submoduleLinearMapComapDef_3 S)) (φ.app ι (AuxStruct26.submoduleLinearMapComapDef_3 T)))) := by
  obtain ⟨N, φ, hs, h⟩ := (pre 𝒰 M).aux_lem_6750 (aux_lem_13907 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => (h ι _ _).symm ▸ tendsto_nhds_lem_45 𝒰 M S T⟩

end aux_sym_4249.AuxNs5059
