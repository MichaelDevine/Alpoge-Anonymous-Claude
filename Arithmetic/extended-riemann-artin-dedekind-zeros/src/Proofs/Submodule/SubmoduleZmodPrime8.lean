module
public import Proofs.Submodule.SubmodulePrimeFilterDefs2
public import Proofs.Submodule.SubmodulePrimeEventually2
public import Proofs.Measure.MeasureZmodPrime149
public import Proofs.LinearMap.LinearMapZmodFilterIff
public import Proofs.Metric.DistNnrealFinsetEq10

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p m : ℕ} [Fact p.Prime]

def aux_decl_293 (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) :=
  ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem zmod_bijective_lem_10 {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (aux_sym_27 p j x, aux_decl_293 p n j x) := by
  have lt : ∀ x : ZMod (p ^ n), x.val / p ^ j < p ^ (n - j) := fun x =>
    Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' h]; exact x.val_lt)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ZMod.val_injective _ ?_, ?_⟩
  · have e₁ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.fst e)
    have e₂ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.snd e)
    rw [Nat.mod_eq_of_lt (lt x), Nat.mod_eq_of_lt (lt y)] at e₂
    rw [← Nat.div_add_mod x.val (p ^ j), ← Nat.div_add_mod y.val (p ^ j), e₁, e₂]
  · simp [← pow_add, Nat.add_sub_of_le h]
variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : aux_sym_10453 p m}

abbrev aux_sym_6593 (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : aux_sym_247 := aux_sym_225 (p ^ (m + 1)) (ι l)

def auxDef_259 (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset aux_sym_247 :=
  (finsetDef_233 (p ^ (m + 1)) ι d).erase (aux_sym_6593 p m ι l)

omit [Fact p.Prime] in
theorem aux_lem_20689 : Disjoint {aux_sym_6593 p m ι l} (auxDef_259 p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
omit [Fact p.Prime] in
theorem aux_mem_lem_2287 {k : ℕ} (hk : k < d) (ne : k ≠ l) : aux_sym_6593 p m ι k ∈ auxDef_259 p m ι l d :=
  Finset.mem_erase.2
    ⟨fun e => ne (ι.injective (AuxNs1767.aux_lem_32138.1 e)), AuxNs1767.aux_iff_lem_1740.2 ⟨k, hk, rfl⟩⟩
omit [Fact p.Prime] in
theorem aux_eq_lem_8943 (hl : l < d) : auxDef_259 p m ι l d ∪ {aux_sym_6593 p m ι l} = finsetDef_233 (p ^ (m + 1)) ι d := by
  rw [auxDef_259, Finset.union_comm, ← Finset.insert_eq,
    Finset.insert_erase (AuxNs1767.aux_iff_lem_1740.2 ⟨l, hl, rfl⟩)]
omit [Fact p.Prime] in
theorem of_finset_lem_47 {I : Finset aux_sym_247} (h : aux_sym_6593 p m ι l ∈ I) :
    DependsOn (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) (I : Set aux_sym_247) := by
  simp only [aux_sym_4243, aux_sym_253, finsupp_eq_lem_8]
  exact AuxNs1767.aux_lem_14394 h
omit [Fact p.Prime] in
private theorem aux_eq_lem_16334 : hyp (1 : aux_sym_2902 p m) l = Finsupp.supported _ _ {l}ᶜ :=
  (Finsupp.supported_eq_span_single _ _).symm
omit [Fact p.Prime] in
theorem aux_eq_zero_lem_599 {a : aux_sym_7019 p m} (h : a ∈ hyp 1 l) : a l = 0 :=
  (Finsupp.mem_supported' _ _).1 (aux_eq_lem_16334 ▸ h) l (by simp)
omit [Fact p.Prime] in
theorem aux_lem_17354 (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (zmodDef_144 ι N) (auxDef_259 p m ι l d : Set aux_sym_247) :=
  fun ω ω' e => funext fun a => aux_sym_7945.of_zmod_finset_lem_24 ι subset_rfl fun n hn => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    exact e _ (aux_mem_lem_2287 ((Finsupp.mem_supported _ _).1 (h a.2) hk)
      fun e' => Finsupp.mem_support_iff.1 hk (e' ▸ aux_eq_zero_lem_599 (h' a.2)))
theorem aux_lem_10693 : (aux_sym_788.aux_decl_51 {aux_sym_6593 p m ι l}).Is (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) := by
  simp only [aux_sym_4243, aux_sym_253, finsupp_eq_lem_8]
  exact aux_lem_19882 (AuxNs1518.aux_sym_2305 (p := p) (j := m)) _
theorem aux_lem_29658 : auxDef_11798 (aux_sym_253 l : aux_sym_7019 p m) :=
  aux_lem_20529 1 l
theorem aux_lem_19671 : AuxNs2909 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) :=
  aux_lem_10788 aux_lem_29658
variable {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  (ok : AuxNs149 p γ lam)
namespace aux_sym_10109
include ok

theorem aux_lem_2543 {n j : ℕ} (hj : j ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    ∃ y, AuxNs3846 y ∧ aux_sym_34 E y ∧
    S.G γ n j E ⊞₂ y = lam • aux_sym_9505 W E ∧
    ∀ j' ≤ j, lam * aux_sym_6129 (S.G γ n j' E) (aux_sym_9505 W E) ≤
      aux_sym_6129 (S.G γ n j' E) (S.G γ n j E) + aux_sym_6129 (S.G γ n j' E) y := by
  have hγ := ok.pf
  obtain ⟨h₁, h₂, ind⟩ := aux_sym_3104.1
    (show AuxNs2909 (aux_sym_352 (aux_sym_27 p j ∘ E) fun ω => aux_decl_293 p n j (E ω)) from
      hE.comp (aux_lem_18682 (Equiv.ofBijective _ (zmod_bijective_lem_10 hj))))
  have up : ∀ i ≤ j, S.G γ n i E = S.G γ j i (aux_sym_27 p j ∘ E) := fun i hi =>
    (congrFun (S.aux_eq_lem_2411 hi hj) E).symm
  have fU := (aux_lem_5172 (fun ω => aux_decl_293 p n j (E ω))).1.smul lam _ (aux_sym_9660 (W := W) h₂.1)
  have fN := (aux_lem_13361 (W := W) h₂.1).smul lam
  have cN := (S.of_nnreal_lem_488 hγ lam j).aux_sym_3123 _ h₁
  have aux_sym_9789 := (S.of_nnreal_lem_488 hγ lam j).eqv.aux_sym_35 h₁
  refine ⟨_ ⊞₂ S.co γ lam j (aux_sym_27 p j ∘ E), (aux_eq_lem_716 ind.symm fN fU aux_sym_9789).2 cN,
    (aux_lem_5172 E).1.box _ (aux_sym_34.mono fU fun _ _ e => congrArg (aux_decl_293 p n j) e) _
      (aux_sym_9789.mono fun _ _ e => congrArg (aux_sym_27 p j) e), ?_,
    fun j' hj' => ?_⟩
  · rw [up j le_rfl, aux_sym_7494,
      ← (dist_eq_lem_62 ind.symm fN fU aux_sym_9789 ((S.aux_sym_10068 hγ le_rfl).eqv.aux_sym_35 h₁)).2,
      aux_sym_7494 (S.co _ _ _ _), S.aux_eq_lem_2323 hγ ok.le h₁, aux_sym_7494, ← aux_sym_7451, ← (aux_sym_9780 ind).1]
    exact congrArg _ (aux_eq_lem_12077 (fun _ _ e => by simp only [aux_sym_352, Function.comp, e])
      fun _ _ e => (zmod_bijective_lem_10 hj).1 e)
  · have d := aux_eq_zero_lem_338 ind ((S.aux_sym_10068 hγ hj').aux_sym_3123 _ h₁) ((S.aux_sym_10068 hγ hj').eqv.aux_sym_35 h₁) fU
    have c := S.aux_eq_lem_12225 hγ ok.le hj' h₁
    rw [← up j' hj'] at d c
    have b := aux_lem_27896 (S.G γ n j' E) (lam • aux_sym_9505 W fun ω => aux_decl_293 p n j (E ω))
      (S.co γ lam j (aux_sym_27 p j ∘ E))
    rw [aux_sym_876, S.aux_sym_3703 hγ (hj'.trans hj) hE, S.gram γ γ n j' j E hγ hγ (hj'.trans hj) hj hE,
      min_eq_left hj']
    linarith
theorem aux_le_lem_3198 (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    aux_sym_6440.aux_sym_9799 (S.G γ (m + 1) j (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) o ∧ AuxNs3846 o ∧ AuxNs6681 {aux_sym_6593 p m ι l} o ∧
      ∀ j' ≤ j, aux_sym_6440.AuxNs5301 (S.G γ (m + 1) j (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) o
        (S.G γ (m + 1) j' (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) := by
  have hB := aux_lem_10693 (p := p) (m := m) (ι := ι) (l := l)
  have hE : AuxNs2909 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) := aux_lem_19671
  obtain ⟨y, aux_sym_6884, aux_sym_4653, sum, aux_sym_2926⟩ := S.aux_lem_2543 ok hj hE
  have on : ∀ {x : W.M.F}, aux_sym_34 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) x → (aux_sym_788.aux_decl_51 {aux_sym_6593 p m ι l}).aux_sym_7508 x :=
    fun h => h.on hB.ge
  obtain ⟨aux_sym_2786, aux_sym_3123, aux_sym_10396, aux_sym_10934⟩ := le_of_nnreal_lem_63 ⟨aux_sym_6884, on aux_sym_4653⟩ (on ((S.aux_sym_10068 ok.pf hj).eqv.aux_sym_35 hE))
    (by rw [hB.top]; exact sum)
  exact ⟨_, aux_sym_2786, aux_sym_3123, aux_sym_7945.iff_of_finset_lem_63.1 aux_sym_10396, fun j' hj' =>
    aux_sym_10934 _ (on ((S.aux_sym_10068 ok.pf (hj'.trans hj)).eqv.aux_sym_35 hE)) (by rw [hB.top]; exact aux_sym_2926 j' hj')⟩
theorem finset_lem_79 (hl : l < d) :
    (aux_sym_4518 (Finset.range d) fun k => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m))) =
      S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) ⊞₂
        aux_sym_4518 ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m)) := by
  have ind : AuxNs2970 fun k : Finset.range d => aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m) := by
    simpa [aux_sym_4243, aux_sym_253, finsupp_eq_lem_8] using (aux_iff_lem_1763.1
      (aux_lem_25377 (AuxNs1518.aux_sym_2305 (p := p) (j := m))
        ((Function.Embedding.subtype (· ∈ Finset.range d)).trans ι))).2
  exact (aux_sym_7945.aux_lem_18019 (Z := fun k => aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m)) ind fun k _ =>
    ⟨(S.of_nnreal_lem_488 ok.pf lam _).aux_sym_3123 _ aux_lem_19671, (S.of_nnreal_lem_488 ok.pf lam _).eqv.aux_sym_35 aux_lem_19671⟩).erase
      (Finset.mem_range.2 hl)
theorem aux_lem_30472 (hl : l < d) (aux_sym_3399 : ∀ k, d ≤ k → aux_sym_253 k ∈ N) (mem : aux_sym_253 l ∈ N) :
    AuxNs6681 (auxDef_259 p m ι l d) (S.aux_sym_10683 γ lam ι N) := by
  have hd : aux_sym_6593 p m ι l ∈ finsetDef_233 (p ^ (m + 1)) ι d := AuxNs1767.aux_iff_lem_1740.2 ⟨l, hl, rfl⟩
  have hE : AuxNs2909 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) := aux_lem_19671
  have aux_sym_6275 := of_finset_lem_47 hd
  have co := S.of_nnreal_lem_488 ok.pf lam (m + 1)
  have aux_sym_10091 := S.aux_eq_lem_2323 ok.pf ok.le hE
  have hA : aux_decl_292 (aux_sym_253 l : aux_sym_7019 p m) (m + 1) = Finsupp.supported _ _ {l} := by
    rw [aux_decl_292, Nat.sub_self, pow_zero, one_smul, Finsupp.supported_eq_span_single, Set.image_singleton]
  have hle : aux_decl_292 (aux_sym_253 l : aux_sym_7019 p m) (m + 1) ≤ N ⊓ low p m d :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_inf.2
      ⟨N.smul_mem _ mem, (low p m d).smul_mem _ (Finsupp.single_mem_supported _ _ hl)⟩)
  have sup : aux_decl_292 (aux_sym_253 l : aux_sym_7019 p m) (m + 1) ⊔ hyp 1 l ⊓ (N ⊓ low p m d) = N ⊓ low p m d := by
    rw [← sup_inf_assoc_of_le _ hle, hA, aux_eq_lem_16334, ← Finsupp.supported_union, Set.union_compl_self,
      Finsupp.supported_univ, top_inf_eq]
  have inf : aux_decl_292 (aux_sym_253 l : aux_sym_7019 p m) (m + 1) ⊓ (hyp 1 l ⊓ (N ⊓ low p m d)) = ⊥ := by
    rw [hA, aux_eq_lem_16334, ← inf_assoc, ← Finsupp.supported_inter, Set.inter_compl_self,
      Finsupp.supported_empty, bot_inf_eq]
  have le' : hyp 1 l ⊓ (N ⊓ low p m d) ≤ low p m d := inf_le_right.trans inf_le_right
  have fg := aux_lem_31501 (aux_lem_15755 d) le'
  have aux_sym_3081 := (S.aux_eq_lem_5915 (ι := ι) ok.pf fg).2.1.mono
    (aux_sym_7945.aux_lem_31701 (aux_lem_17354 le' inf_le_left))
  have aux_sym_10569 : aux_sym_34 (aux_sym_9859 (auxDef_259 p m ι l d)) (aux_sym_4518 ((Finset.range d).erase l) _) :=
    (aux_lem_5172 _).1.aux_sym_4518 fun k hk => (co.eqv.aux_sym_35 aux_lem_19671).mono (aux_sym_7945.aux_lem_31701
      (of_finset_lem_47 (aux_mem_lem_2287 (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk))))
  have aux_sym_6904 := (S.aux_sym_10068 ok.pf le_rfl).eqv.aux_sym_35 hE
  have aux_sym_3686 := co.eqv.aux_sym_35 hE
  have aux_sym_2786 := aux_lem_20007 ((aux_sym_7494 _ _).trans (of_finset_lem_244 (W := W) (finsetDef_233 (p ^ (m + 1)) ι d))) lam
  have par := fun {x : W.M.F} (h : AuxNs6681 (finsetDef_233 (p ^ (m + 1)) ι d) x) =>
    (DistNnrealNs3.aux_lem_10161 h).symm.aux_lem_238 lam
  have lc := aux_sym_3081.aux_sym_7447 (aux_sym_7945.of_finset_lem_354 _)
  have h_step_35810 := aux_sym_10569.aux_sym_7447 (aux_sym_7945.of_finset_lem_354 _)
  have pc := par (lc.mono (Finset.erase_subset _ _))
  have pB := par (h_step_35810.mono (Finset.erase_subset _ _))
  have hF : aux_sym_9505 W (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) = aux_sym_9505 W (aux_sym_9859 {aux_sym_6593 p m ι l}) := aux_lem_10693.top.symm
  rw [S.aux_eq_lem_11996 ok aux_sym_3399, ← sup, ← aux_sym_4274 (S.aux_sym_10777 γ ι (_ ⊔ _)), ← S.aux_eq_zero_lem_2078 (ι := ι) (m := m) ok.pf,
    ← inf,
    ← S.aux_eq_lem_13564 (ι := ι) (N := aux_decl_292 (aux_sym_253 l : aux_sym_7019 p m) (m + 1)) ok.pf (Submodule.fg_span_singleton _) fg,
    S.aux_eq_lem_15536 ok.pf aux_lem_29658 le_rfl, finsetDef_187, S.finset_lem_79 ok hl,
    ← aux_sym_5591.aux_lem_58 aux_sym_2786 ((par (aux_sym_6904.aux_sym_7447 aux_sym_6275)).box aux_sym_2786 pc)
      ((par (aux_sym_3686.aux_sym_7447 aux_sym_6275)).box aux_sym_2786 pB),
    (dist_eq_lem_155 (of_finset_lem_76 (of_finset_lem_47 (Finset.mem_singleton_self _))
      (aux_sym_7945.of_finset_lem_354 _) aux_lem_20689) ((S.aux_sym_10068 ok.pf le_rfl).aux_sym_3123 _ hE)
      (co.aux_sym_3123 _ hE) (by rw [aux_sym_10091]; exact (aux_lem_13361 hE.1).smul lam)
      aux_sym_6904 aux_sym_3686 aux_sym_3081 aux_sym_10569).2.2, aux_sym_10091, aux_sym_7494 (lam • _),
    aux_sym_5591.aux_lem_58 aux_sym_2786 (pc.box aux_sym_2786 pB) ((par ((aux_sym_9660 (W := W) hE.1).aux_sym_7447 aux_sym_6275)).smul lam),
    hF, ← aux_sym_7451, ← aux_eq_lem_8943 hl, ← aux_eq_lem_14088 aux_lem_20689.symm]
  exact (of_finset_lem_31 _).1.box _ ((of_finset_lem_31 _).1.box _ lc _ h_step_35810) _
    ((of_finset_lem_31 _).1.smul _ _ (DistNnrealNs3.of_finset_lem_296 _))
theorem aux_exists_lem_318 (h : AuxNs6004 1 l N) : ∃ d, AuxNs6681 (auxDef_259 p m ι l d) (S.aux_sym_10683 γ lam ι N) := by
  rcases h with ⟨fg, hy⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := aux_iff_lem_159.1 fg
    refine ⟨d, ?_⟩
    rw [S.aux_eq_lem_9022 fg]
    exact (S.aux_eq_lem_5915 ok.pf fg).2.1.aux_sym_7447 (aux_lem_17354 hd hy)
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    exact ⟨max d (l + 1), S.aux_lem_30472 ok (lt_max_of_lt_right l.lt_succ_self)
      (fun k hk => hd k (le_of_max_le_left hk)) mem⟩
end aux_sym_10109
end aux_sym_4249.AuxNs4096
