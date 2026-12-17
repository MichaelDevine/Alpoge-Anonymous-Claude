module
public import Proofs.Submodule.SubmodulePrimeFilterDefs
public import Proofs.Submodule.SubmodulePrimeEventually
public import Proofs.Measure.MeasureZmodPrime52
public import Proofs.Topology.ZmodFilterFinsetEq
public import Proofs.Metric.DistNormNnrealEq

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime]

def aux_decl_293 (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) := ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem zmod_bijective_lem_10 {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (aux_sym_27 p j x, aux_decl_293 p n j x) := by
  have pow : p ^ n = p ^ j * p ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have val : ∀ x : ZMod (p ^ n), (aux_decl_293 p n j x).val = x.val / p ^ j := fun x =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow ▸ x.val_lt))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, by simpa using pow⟩
  have low : x.val % p ^ j = y.val % p ^ j := by
    simpa only [aux_sym_27, ZMod.val_natCast] using congrArg (fun q => q.1.val) e
  have high : x.val / p ^ j = y.val / p ^ j := by
    simpa only [val] using congrArg (fun q => q.2.val) e
  refine ZMod.val_injective _ ?_
  rw [← Nat.div_add_mod x.val (p ^ j), low, high, Nat.div_add_mod]

variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : aux_sym_10453 p m}

abbrev aux_sym_6593 (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : aux_sym_247 := aux_sym_225 (p ^ (m + 1)) (ι l)

def auxDef_259 (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset aux_sym_247 := (finsetDef_233 (p ^ (m + 1)) ι d).erase (aux_sym_6593 p m ι l)

omit [Fact p.Prime] in
theorem aux_lem_20689 : Disjoint {aux_sym_6593 p m ι l} (auxDef_259 p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)

omit [Fact p.Prime] in
theorem aux_mem_lem_2287 {k : ℕ} (hk : k < d) (ne : k ≠ l) : aux_sym_6593 p m ι k ∈ auxDef_259 p m ι l d :=
  Finset.mem_erase.2 ⟨fun e => ne (ι.injective (AuxNs1767.aux_lem_32138.1 e)), AuxNs1767.aux_iff_lem_1740.2 ⟨k, hk, rfl⟩⟩

omit [Fact p.Prime] in
theorem aux_eq_lem_8943 (hl : l < d) : auxDef_259 p m ι l d ∪ {aux_sym_6593 p m ι l} = finsetDef_233 (p ^ (m + 1)) ι d := by
  rw [Finset.union_comm, ← Finset.insert_eq]
  exact Finset.insert_erase (AuxNs1767.aux_iff_lem_1740.2 ⟨l, hl, rfl⟩)

omit [Fact p.Prime] in
theorem of_finset_lem_47 {I : Finset aux_sym_247} (h : aux_sym_6593 p m ι l ∈ I) : DependsOn (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) (I : Set aux_sym_247) := by
  rw [aux_sym_4243, aux_sym_253, finsupp_eq_lem_8]
  exact AuxNs1767.aux_lem_14394 h

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_599 {a : aux_sym_7019 p m} (h : a ∈ hyp 1 l) : a l = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Finsupp.lapply l))).2 ?_ h
  rintro _ ⟨k, hk, rfl⟩
  exact Finsupp.single_eq_of_ne' hk

omit [Fact p.Prime] in
theorem aux_lem_17354 (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (zmodDef_144 ι N) (auxDef_259 p m ι l d : Set aux_sym_247) := fun ω ω' e => funext fun a => by
  simp only [zmodDef_144, aux_sym_4243, aux_sym_198]
  refine Finsupp.sum_congr fun k hk => congrArg (a.1 k * ·) (AuxNs1767.aux_lem_14394 (aux_mem_lem_2287 ?_ ?_) e)
  · exact (Finsupp.mem_supported _ _).1 (h a.2) hk
  · rintro rfl
    exact Finsupp.mem_support_iff.1 hk (aux_eq_zero_lem_599 (h' a.2))

theorem aux_lem_10693 : (aux_sym_788.aux_decl_51 {aux_sym_6593 p m ι l}).Is (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) := by
  rw [aux_sym_4243, aux_sym_253, finsupp_eq_lem_8]
  exact aux_lem_19882 (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt) _

theorem aux_lem_29658 : auxDef_11798 (aux_sym_253 l : aux_sym_7019 p m) := aux_lem_20529 1 l

theorem aux_lem_19671 : AuxNs2909 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) := aux_lem_10788 aux_lem_29658

variable {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0} (ok : AuxNs149 p γ lam)
namespace aux_sym_10109
include ok

theorem aux_lem_2543 {n j : ℕ} (hj : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) : ∃ y, AuxNs3846 y ∧ aux_sym_34 E y ∧
    S.G γ n j E ⊞₂ y = lam • aux_sym_9505 W E ∧
    ∀ j' ≤ j, lam * aux_sym_6129 (S.G γ n j' E) (aux_sym_9505 W E) ≤ aux_sym_6129 (S.G γ n j' E) (S.G γ n j E) + aux_sym_6129 (S.G γ n j' E) y := by
  have bij := zmod_bijective_lem_10 (p := p) hj
  have two : AuxNs2909 (aux_sym_352 (aux_sym_27 p j ∘ E) (aux_decl_293 p n j ∘ E)) := aux_sym_1069.aux_lem_17925 hE (.ofBijective _ bij)
  obtain ⟨u₁, aux_sym_2424, ind⟩ := aux_sym_3104.1 two
  have co := S.of_nnreal_lem_488 ok.pf lam j
  have h_step_46425 : AuxNs3846 (lam • aux_sym_9505 W (aux_decl_293 p n j ∘ E)) := (aux_lem_13361 aux_sym_2424.1).smul lam
  have aux_sym_5389 : aux_sym_34 (aux_decl_293 p n j ∘ E) (lam • aux_sym_9505 W (aux_decl_293 p n j ∘ E)) := (aux_lem_5172 _).1.smul lam _ (aux_sym_9660 aux_sym_2424.1)
  have low : ∀ j' ≤ j, S.G γ n j' E = S.G γ j j' (aux_sym_27 p j ∘ E) := fun j' h => by rw [← S.aux_eq_lem_2411 h hj]
  have aux_sym_2841 := fun j' (h : j' ≤ j) => S.aux_sym_10068 ok.pf h
  refine ⟨S.co γ lam j (aux_sym_27 p j ∘ E) ⊞₂ lam • aux_sym_9505 W (aux_decl_293 p n j ∘ E),
    (aux_eq_lem_716 ind (co.aux_sym_3123 _ u₁) (co.eqv.aux_sym_35 u₁) aux_sym_5389).2 h_step_46425,
    (aux_lem_5172 E).1.box _ ((co.eqv.aux_sym_35 u₁).mono (aux_sym_1069.aux_lem_24822 E _)) _ (aux_sym_5389.mono (aux_sym_1069.aux_lem_24822 E _)), ?_,
    fun j' h => ?_⟩
  · rw [low j le_rfl, aux_sym_7494, aux_sym_7494 (S.co _ _ _ _),
      ← (dist_eq_lem_62 ind.symm h_step_46425 aux_sym_5389 (co.eqv.aux_sym_35 u₁) ((aux_sym_2841 j le_rfl).eqv.aux_sym_35 u₁)).2, aux_sym_7494 (S.co _ _ _ _),
      S.aux_eq_lem_2323 ok.pf ok.le u₁, ← aux_sym_7451, aux_sym_7494, ← (aux_sym_9780 ind).1]
    exact congrArg _ (aux_eq_lem_12077 (aux_sym_1069.aux_lem_24822 E fun x => (aux_sym_27 p j x, aux_decl_293 p n j x))
      fun _ _ e => bij.1 e)
  · have lower := aux_lem_27896 (S.G γ n j' E) (S.co γ lam j (aux_sym_27 p j ∘ E)) (lam • aux_sym_9505 W (aux_decl_293 p n j ∘ E))
    have gram := S.gram γ γ n j' j E ok.pf ok.pf (h.trans hj) hj hE
    rw [min_eq_left h] at gram
    rw [aux_sym_876 _ (aux_sym_9505 W E), S.aux_sym_3703 ok.pf (h.trans hj) hE, gram]
    nth_rw 1 2 [low j' h] at lower
    rw [S.aux_eq_lem_12225 ok.pf ok.le h u₁, aux_eq_zero_lem_338 ind ((aux_sym_2841 j' h).aux_sym_3123 _ u₁) ((aux_sym_2841 j' h).eqv.aux_sym_35 u₁) aux_sym_5389] at lower
    linarith

theorem aux_le_lem_3198 (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    aux_sym_6440.aux_sym_9799 (S.G γ (m + 1) j (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) o ∧ AuxNs3846 o ∧ AuxNs6681 {aux_sym_6593 p m ι l} o ∧
      ∀ j' ≤ j, aux_sym_6440.AuxNs5301 (S.G γ (m + 1) j (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) o (S.G γ (m + 1) j' (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) := by
  obtain ⟨y, hN, fix, sum, prod⟩ := S.aux_lem_2543 ok hj (aux_lem_19671 (ι := ι) (l := l))
  have on := fun j' (h : j' ≤ j) =>
    ((S.aux_sym_10068 ok.pf (h.trans hj)).eqv.aux_sym_35 (aux_lem_19671 (ι := ι) (l := l))).on aux_lem_10693.ge
  obtain ⟨aux_sym_2786, hN', aux_sym_10396, aux_sym_10934⟩ := le_of_nnreal_lem_63 ⟨hN, fix.on aux_lem_10693.ge⟩ (on j le_rfl) (by rw [sum, aux_lem_10693.top])
  refine ⟨_, aux_sym_2786, hN', by simpa [aux_sym_788.aux_sym_7508, aux_sym_788.aux_decl_51] using aux_sym_10396, fun j' h => aux_sym_10934 _ (on j' h) ?_⟩
  rw [aux_lem_10693.top]
  exact prod j' h

theorem finset_lem_79 (hl : l < d) :
    (aux_sym_4518 (Finset.range d) fun k => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m))) =
      S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) ⊞₂
        aux_sym_4518 ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m)) := by
  have co := S.of_nnreal_lem_488 ok.pf lam (m + 1)
  obtain ⟨𝒦, flat, mem, -⟩ := aux_mem_lem_1470 (aux_iff_lem_1763.1 (aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p m) d)).2
    (x := fun k : Fin d => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m))) fun k => ⟨co.aux_sym_3123 _ aux_lem_19671, co.eqv.aux_sym_35 aux_lem_19671⟩
  have ins := Finset.insert_erase (Finset.mem_range.2 hl)
  nth_rw 1 [← ins]
  exact eq_of_finset_lem_289 flat (Finset.notMem_erase l _) fun k hk => mem ⟨k, Finset.mem_range.1 (ins ▸ hk)⟩

theorem aux_lem_30472 (hl : l < d) (aux_sym_3399 : ∀ k, d ≤ k → aux_sym_253 k ∈ N) (mem : aux_sym_253 l ∈ N) :
    AuxNs6681 (auxDef_259 p m ι l d) (S.aux_sym_10683 γ lam ι N) := by
  set N₀ := N ⊓ low p m d ⊓ hyp 1 l with hN₀
  set J := auxDef_259 p m ι l d
  set E := aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)
  have h_step_45138 : N₀.FG := aux_lem_31501 (aux_lem_15755 d) (inf_le_left.trans inf_le_right)
  have line : aux_decl_292 (aux_sym_253 l) (m + 1) ≤ N ⊓ low p m d := by
    rw [aux_eq_lem_2083, Submodule.span_singleton_le_iff_mem]
    exact ⟨mem, Finsupp.single_mem_supported _ _ hl⟩
  have compl : IsCompl (aux_decl_292 (aux_sym_253 l : aux_sym_7019 p m) (m + 1)) (hyp 1 l) := aux_eq_lem_2083 (aux_sym_253 l : aux_sym_7019 p m) ▸ aux_lem_18701 1 l
  have split : S.aux_sym_10777 γ ι (N ⊓ low p m d) = S.G γ (m + 1) (m + 1) E ⊞₂ S.aux_sym_10777 γ ι N₀ := by
    rw [← S.aux_eq_lem_15536 ok.pf aux_lem_29658 le_rfl, S.aux_eq_lem_13564 ok.pf (aux_lem_21026 _ _) h_step_45138,
      (compl.disjoint.mono_right inf_le_right).eq_bot, S.aux_eq_zero_lem_2078 ok.pf, aux_sym_4274, hN₀, inf_comm _ (hyp 1 l),
      ← sup_inf_assoc_of_le _ line, compl.sup_eq_top, top_inf_eq]
  have co := S.of_nnreal_lem_488 ok.pf lam (m + 1)
  have top := S.aux_sym_10068 ok.pf (le_refl (m + 1))
  have sum := S.aux_eq_lem_2323 ok.pf ok.le (aux_lem_19671 (ι := ι) (l := l) (m := m))
  have h_step_10094 : aux_sym_34 (aux_sym_9859 J) (S.aux_sym_10777 γ ι N₀) := (S.aux_eq_lem_5915 ok.pf h_step_45138).2.1.mono
    (DistNnrealNs3.aux_lem_4118 (aux_lem_17354 (inf_le_left.trans inf_le_right) inf_le_right))
  set C := aux_sym_4518 ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m))
  have aux_sym_10901 : aux_sym_34 (aux_sym_9859 J) C := (aux_lem_5172 _).1.aux_sym_4518 fun k hk => (co.eqv.aux_sym_35 aux_lem_19671).mono
    (DistNnrealNs3.aux_lem_4118 (of_finset_lem_47
      (aux_mem_lem_2287 (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk))))
  have h_step_43388 : DependsOn E ({aux_sym_6593 p m ι l} : Finset aux_sym_247) := of_finset_lem_47 (Finset.mem_singleton_self _)
  have ind : Indep E (aux_sym_9859 J) := of_finset_lem_76 h_step_43388 (aux_sym_1069.of_finset_lem_354 J) aux_lem_20689
  have o := ((of_finset_lem_244 (W := W) (finsetDef_233 (p ^ (m + 1)) ι d)).smul lam).symm
  have aux_sym_549 : ∀ {y : W.M.F}, aux_sym_34 E y → AuxNs6681 (finsetDef_233 (p ^ (m + 1)) ι d) y := fun h =>
    (h.aux_sym_7447 h_step_43388).mono (aux_eq_lem_8943 hl ▸ Finset.subset_union_right)
  have h_step_9913 : ∀ {y : W.M.F}, aux_sym_34 (aux_sym_9859 J) y → AuxNs6681 (finsetDef_233 (p ^ (m + 1)) ι d) y := fun h =>
    (h.aux_sym_7447 (aux_sym_1069.of_finset_lem_354 J)).mono (Finset.erase_subset _ _)
  have aux_sym_4773 := fun {y : W.M.F} (h : AuxNs6681 (finsetDef_233 (p ^ (m + 1)) ι d) y) =>
    ((of_finset_lem_244 _).of_nnreal_lem_149 h.aux_sym_10934 lam).symm
  have cone := (of_finset_lem_31 (X := W.M.F) (finsetDef_233 (p ^ (m + 1)) ι d)).1
  have aux_sym_1803 := (aux_lem_5172 _).1.box _ h_step_10094 _ aux_sym_10901
  have aux_sym_1778 : aux_sym_34 E (lam • aux_sym_9505 W E) := (aux_lem_5172 _).1.smul lam _ (aux_sym_9660 ⟨_, h_step_43388⟩)
  have drop : finsetDef_215 W J = aux_sym_9505 W E ⊞₂ finsetDef_215 W (finsetDef_233 (p ^ (m + 1)) ι d) := by
    rw [aux_eq_lem_14088 aux_lem_20689.symm, aux_eq_lem_8943 hl, ← aux_lem_10693.top]
    rfl
  rw [S.aux_eq_lem_11996 ok aux_sym_3399, split, finsetDef_187, S.finset_lem_79 ok hl,
    ← o.aux_eq_lem_3409 (aux_sym_4773 (cone.box _ (aux_sym_549 (top.eqv.aux_sym_35 aux_lem_19671)) _ (h_step_9913 h_step_10094)))
      (aux_sym_4773 (cone.box _ (aux_sym_549 (co.eqv.aux_sym_35 aux_lem_19671)) _ (h_step_9913 aux_sym_10901))),
    (dist_eq_lem_155 ind (top.aux_sym_3123 _ aux_lem_19671) (co.aux_sym_3123 _ aux_lem_19671) (sum ▸ (aux_lem_13361 ⟨_, h_step_43388⟩).smul lam)
      (top.eqv.aux_sym_35 aux_lem_19671) (co.eqv.aux_sym_35 aux_lem_19671) h_step_10094 aux_sym_10901).2.2, sum, aux_sym_7494 (lam • aux_sym_9505 W E),
    o.aux_eq_lem_3409 (aux_sym_4773 (h_step_9913 aux_sym_1803)) (aux_sym_4773 (aux_sym_549 aux_sym_1778)), ← aux_sym_7451, ← drop]
  exact (of_finset_lem_31 J).1.box _ (aux_sym_1803.aux_sym_7447 (aux_sym_1069.of_finset_lem_354 J)) _
    ((of_finset_lem_31 J).1.smul lam _ (DistNnrealNs3.of_finset_lem_296 J))

theorem aux_exists_lem_318 (h : AuxNs6004 1 l N) : ∃ d, AuxNs6681 (auxDef_259 p m ι l d) (S.aux_sym_10683 γ lam ι N) := by
  rcases h with ⟨fg, le⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := aux_iff_lem_159.1 fg
    exact ⟨d, S.aux_eq_lem_9022 fg ▸ (S.aux_eq_lem_5915 ok.pf fg).2.1.aux_sym_7447 (aux_lem_17354 hd le)⟩
  · obtain ⟨d, aux_sym_3399, hl⟩ := ((eventually_forall_ge_atTop.2 cof).and (eventually_gt_atTop l)).exists
    exact ⟨d, S.aux_lem_30472 ok hl aux_sym_3399 mem⟩

end aux_sym_10109
end aux_sym_4249.AuxNs4096
