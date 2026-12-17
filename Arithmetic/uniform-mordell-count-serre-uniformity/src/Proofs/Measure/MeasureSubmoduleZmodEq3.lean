module
public import Proofs.Metric.ZmodPrimeDistNe
public import Proofs.Measure.MeasureSubmoduleZmod4
public import Proofs.Metric.DistNormNnrealEq
import Proofs.Topology.SubgroupZmodPrimeLe

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_4249.AuxNs4096.MeasureSubmoduleNs3
open aux_sym_10020 aux_sym_1256 aux_sym_7945
variable {p m : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {d : ℕ}
  {N C C' : aux_sym_10453 p m}

theorem aux_eq_lem_11951 (d : ℕ) : low p m d = aux_decl_431 (1 : aux_sym_2902 p m) fun _ : Fin d => m + 1 := by
  ext a
  rw [zmod_iff_lem_12 fun _ => le_rfl, low, Finsupp.mem_supported']
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and, Set.mem_Iio, not_lt]
  rfl

theorem aux_lem_16883 {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' :=
  Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem aux_lem_9004 (d : ℕ) : Disjoint (low p m d) (.span _ {aux_sym_253 d}) :=
  (aux_lem_13876 d).disjoint.mono_right (Submodule.span_mono (by rintro _ rfl; exact ⟨d, Set.self_mem_Ici, rfl⟩))

theorem aux_eq_lem_14034 (h : aux_sym_253 d ∈ C) : C ⊓ low p m (d + 1) = .span _ {aux_sym_253 d} ⊔ C ⊓ low p m d := by
  have e : low p m (d + 1) = .span _ {aux_sym_253 d} ⊔ low p m d := by
    rw [low, low, show Set.Iio (d + 1) = {d} ∪ Set.Iio d by ext; simp, Finsupp.supported_union,
      Finsupp.supported_eq_span_single _ {d}, Set.image_singleton]
  rw [e, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h), inf_comm]

theorem aux_eq_lem_1667 (h : ∀ l, d ≤ l → aux_sym_253 l ∈ C) (h' : ∀ l, d ≤ l → aux_sym_253 l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = (C ⊓ low p m d ⊔ C' ⊓ low p m d) ⊔ aux_sym_3399 1 d := by
    rw [sup_sup_distrib_right, ← aux_eq_lem_689 h, ← aux_eq_lem_689 h']
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right), (aux_lem_13876 d).symm.inf_eq_bot, sup_bot_eq]

theorem aux_eq_lem_13282 (h : N.FG) (C : aux_sym_10453 p m) : auxDef_5109 N C = auxDef_5109 N ⊥ - auxDef_5109 (N ⊓ C) ⊥ := by
  rw [aux_eq_lem_1478 bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h), aux_eq_lem_14021, add_sub_cancel_right]

theorem aux_eq_lem_2746 (h : ∀ l, d ≤ l → aux_sym_253 l ∈ C) : auxDef_5109 ⊤ C = auxDef_5109 (low p m d) ⊥ - auxDef_5109 (C ⊓ low p m d) ⊥ := by
  have top : low p m d ⊔ C = ⊤ :=
    top_le_iff.1 ((aux_lem_13876 d).sup_eq_top.ge.trans (sup_le_sup_left (le_sup_right.trans (aux_eq_lem_689 h).ge) _))
  rw [← top, aux_eq_lem_14629, aux_eq_lem_13282 (aux_lem_15755 d), inf_comm]

theorem aux_eq_lem_11541 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) :
    integralPrimeNnrealDef p γ γ + integralPrimeNnrealDef p γ (lam • nnrealIndicatorDef_3 p - γ) = lam * integralPrimeNnrealDef_3 p γ := by
  rw [← eq_of_nnreal_lem_165 hγ.1 ((aux_lem_31020.smul lam).aux_sym_60 hγ.1.1).1 hγ.1, integralPrimeNnrealDef, integralPrimeNnrealDef_3, ← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp [nnrealIndicatorDef_3, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem aux_lem_19671 (l : ℕ) : AuxNs2909 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) := aux_lem_9358 ι 1 l

theorem of_finset_lem_240 (s : Finset ℕ) : AuxNs2970 fun l : s => aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m) :=
  (aux_iff_lem_1763.1 (AuxNs1767.of_finset_lem_372 ι (1 : aux_sym_2902 p m) s)).2

theorem aux_lem_15738 {l : ℕ} (h : l < d) {y : W.M.F} (hy : aux_sym_34 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) y) :
    aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) y :=
  hy.mono (aux_lem_31701 (of_zmod_finset_lem_26 ι (Finsupp.support_single_subset.trans (by simpa using h))))

theorem aux_eq_lem_1648 (q d : ℕ) : finsetDef_233 q ι (d + 1) = finsetDef_233 q ι d ∪ finsetDef_354 q ι {d} := by
  rw [finsetDef_233, finsetDef_233, ← Finset.image_union, Finset.range_add_one, Finset.insert_eq, Finset.union_comm]

theorem aux_lem_31894 (q d : ℕ) : Disjoint (finsetDef_233 q ι d) (finsetDef_354 q ι {d}) := of_finset_lem_106 (by simp)

theorem aux_lem_6768 (d : ℕ) : Indep (aux_sym_4243 ι (aux_sym_253 d : aux_sym_7019 p m)) (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) :=
  of_finset_lem_76 (of_zmod_finset_lem_24 ι (s := {d}) Finsupp.support_single_subset) (of_finset_lem_354 _)
    (aux_lem_31894 _ d).symm

theorem aux_eq_lem_5390 (d : ℕ) : aux_sym_9505 W (aux_sym_4243 ι (aux_sym_253 d : aux_sym_7019 p m)) = aux_sym_9505 W (aux_sym_9859 (finsetDef_354 (p ^ (m + 1)) ι {d})) := by
  rw [eq_of_finset_lem_65, aux_sym_7945.aux_eq_lem_1467, aux_sym_4243, finsupp_eq_lem_8, ← (aux_lem_19882 (aux_le_lem_115 p m) _).top, eq_of_finset_lem_440]

variable [W.IsDense]

theorem eq_of_nnreal_finset_lem_4 {I : Finset aux_sym_247} {x y : W.M.F} (hx : AuxNs6681 I x) (hy : AuxNs6681 I y) (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • finsetDef_215 W I) = x ⊞₂ y ⊞₂ c • finsetDef_215 W I :=
  (aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_lem_20007 (aux_eq_zero_lem_812 I) c) ((aux_lem_24732 hx).aux_lem_238 c) ((aux_lem_24732 hy).aux_lem_238 c)).symm

theorem finset_lem_12 {x : ℕ → W.M.F} (hx : ∀ l, AuxNs3846 (x l) ∧ aux_sym_34 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) (x l)) (d : ℕ) :
    AuxNs3846 (aux_sym_4518 (Finset.range d) x) ∧ aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) (aux_sym_4518 (Finset.range d) x) :=
  ⟨(sum_eq_lem_318 (Z := fun l => aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) (of_finset_lem_240 _) fun l _ => aux_lem_32744 (hx l).1 (hx l).2).1,
    (aux_lem_5172 _).1.aux_sym_4518 fun l hl => aux_lem_15738 (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : aux_sym_10109 D) (hγ : aux_sym_8188 p γ)
include hγ

theorem aux_lem_26873 (h : N ≤ low p m d) : aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) (S.aux_sym_10777 γ ι N) :=
  (S.aux_eq_lem_5915 hγ (aux_lem_31501 (aux_lem_15755 d) h)).2.1.mono (aux_lem_31701 (aux_lem_22939 h))

theorem aux_lem_9831 (h : N ≤ low p m d) : AuxNs6681 (finsetDef_233 (p ^ (m + 1)) ι d) (S.aux_sym_10777 γ ι N) :=
  (aux_lem_26873 S hγ h).aux_sym_7447 (of_finset_lem_354 _)

theorem aux_lem_6546 {n : ℕ} {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) : AuxNs3846 (S.G γ n n E) ∧ aux_sym_34 E (S.G γ n n E) :=
  ⟨(S.aux_sym_10068 hγ le_rfl).aux_sym_3123 E hE, (S.aux_sym_10068 hγ le_rfl).eqv.aux_sym_35 hE⟩

theorem aux_lem_6079 {n : ℕ} {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) (lam : ℝ≥0) :
    AuxNs3846 (S.co γ lam n E) ∧ aux_sym_34 E (S.co γ lam n E) :=
  ⟨(S.of_nnreal_lem_488 hγ lam n).aux_sym_3123 E hE, (S.of_nnreal_lem_488 hγ lam n).eqv.aux_sym_35 hE⟩

theorem of_zmod_lem_14 (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    AuxNs2000 E (S.G γ n n E) (S.co γ lam n E) :=
  ⟨(aux_lem_6546 S hγ hE).1, (aux_lem_6079 S hγ hE lam).1, S.aux_eq_lem_2323 hγ le hE ▸ (aux_lem_13361 hE.1).smul lam, (aux_lem_6546 S hγ hE).2,
    (aux_lem_6079 S hγ hE lam).2⟩

theorem finset_lem_34 (d : ℕ) : S.aux_sym_10777 γ ι (low p m d) =
    aux_sym_4518 (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) := by
  have flat : AuxNs3828 (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) :=
    aux_lem_18019 (Z := fun l => aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) (of_finset_lem_240 _) fun l _ => aux_lem_6546 S hγ (aux_lem_19671 l)
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ] at flat ⊢
  rw [flat.map, aux_eq_lem_11951, S.aux_eq_lem_9565 hγ fun _ => le_rfl]
  rfl

theorem aux_eq_lem_11531 (h : N ≤ low p m d) :
    S.aux_sym_10777 γ ι (.span _ {aux_sym_253 d} ⊔ N) = S.G γ (m + 1) (m + 1) (aux_sym_4243 ι (aux_sym_253 d : aux_sym_7019 p m)) ⊞₂ S.aux_sym_10777 γ ι N := by
  rw [← S.aux_eq_lem_15536 hγ (show auxDef_11798 (aux_sym_253 d : aux_sym_7019 p m) from aux_lem_20529 1 d) le_rfl, aux_eq_lem_2083,
    S.aux_eq_lem_13564 hγ (Submodule.fg_span_singleton _) (aux_lem_31501 (aux_lem_15755 d) h),
    ((aux_lem_9004 d).symm.mono_right h).eq_bot, S.aux_eq_zero_lem_2078 hγ, aux_sym_4274]

theorem finset_lem_86 (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.aux_sym_10777 γ ι (low p m d) ⊞₂ aux_sym_4518 (Finset.range d) (fun l => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) =
      lam • aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) := by
  rw [finset_lem_34 S hγ, finset_lem_60 ι (aux_lem_851 d : AuxNs4788.AuxStruct101 (1 : aux_sym_2902 p m) d), aux_sym_670,
    (sum_eq_lem_318 (Z := fun l => aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) (of_finset_lem_240 _) fun l _ => of_zmod_lem_14 S hγ le (aux_lem_19671 l)).2.2]
  exact aux_sym_7945.aux_eq_lem_11186 fun l _ => S.aux_eq_lem_2323 hγ le (aux_lem_19671 l)

theorem finset_le_lem_21 (h : N ≤ low p m d) : integralPrimeNnrealDef p γ (lam • nnrealIndicatorDef_3 p - γ) * auxDef_5109 N ⊥ ≤
    aux_sym_6129 (S.aux_sym_10777 γ ι N) (aux_sym_4518 (Finset.range d) fun l => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) := by
  have hγ' : aux_sym_8188 p (lam • nnrealIndicatorDef_3 p - γ) := (aux_lem_31020.smul lam).aux_sym_60 hγ.1.1
  have aux_sym_7679 : ∀ l, AuxNs3846 (lam • aux_sym_5108 D (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) ∧
      aux_sym_34 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) (lam • aux_sym_5108 D (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) := fun l =>
    ⟨((aux_sym_10109.aux_lem_27304 (D := D) _).aux_sym_3123 _ (aux_lem_19671 l)).smul lam,
      (aux_lem_5172 _).1.smul lam _ ((aux_sym_10109.aux_lem_27304 (D := D) _).eqv.aux_sym_35 (aux_lem_19671 l))⟩
  have aux_sym_2649 : ∀ E, S.G (lam • nnrealIndicatorDef_3 p - γ) (m + 1) (m + 1) E ⊞₂ lam • aux_sym_5108 D (m + 1) E = S.co γ lam (m + 1) E :=
    fun E => by rw [S.eq_of_nnreal_lem_527]; rfl
  have split := (sum_eq_lem_318 (s := Finset.range d) (Z := fun l => aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) (of_finset_lem_240 _) fun l _ =>
    ⟨(aux_lem_6546 S hγ' (aux_lem_19671 l)).1, (aux_sym_7679 l).1, aux_sym_2649 _ ▸ (aux_lem_6079 S hγ (aux_lem_19671 l) lam).1,
      (aux_lem_6546 S hγ' (aux_lem_19671 l)).2, (aux_sym_7679 l).2⟩).2.2
  simp only [aux_sym_2649] at split
  rw [← split, ← finset_lem_34 S hγ', ← S.eq_of_nnreal_lem_539 hγ hγ' h]
  exact (le_add_of_nonneg_right
    (S.aux_le_lem_6992 hγ (aux_lem_31501 (aux_lem_15755 d) h) ⟨_, (finset_lem_12 aux_sym_7679 d).2⟩)).trans (aux_lem_27896 _ _ _)

end aux_sym_4249.AuxNs4096.MeasureSubmoduleNs3
