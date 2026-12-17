import Proofs.General.AuxDefs32

namespace aux_sym_5167.AuxNs99.AuxNs3731
open aux_sym_6463.V Polynomial
open scoped Classical Polynomial.Bivariate
variable {K L : Type} [Field K] [Field L] [Algebra K L] {P P' : Subring K → Prop}

theorem subring_lem_3 (p : Prop) : subringFinsetDef fun _ : Subring K => p := fun _ h => ⟨∅, by simp, fun _ _ => h⟩

theorem aux_mem_lem_1520 (a : K) : subringFinsetDef fun R : Subring K => a ∈ R :=
  fun _ h => ⟨{a}, by simpa, fun _ h => by simpa using h⟩

theorem aux_lem_17645 (h : subringFinsetDef P) (e : ∀ R, P' R ↔ P R) : subringFinsetDef P' := by
  rwa [show P' = P from funext fun R => propext (e R)]

theorem aux_lem_16607 (h : subringFinsetDef P) (h' : subringFinsetDef P') : subringFinsetDef fun R => P R ∧ P' R := fun R ⟨a, a'⟩ => by
  obtain ⟨s, hs, f⟩ := h R a
  obtain ⟨s', hs', f'⟩ := h' R a'
  refine ⟨s ∪ s', by simp [hs, hs'], fun R' e => ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at e
  exact ⟨f _ e.1, f' _ e.2⟩

theorem exists_of_subring_lem_3 {ι : Sort*} {P : ι → Subring K → Prop} (h : ∀ i, subringFinsetDef (P i)) : subringFinsetDef fun R => ∃ i, P i R :=
  fun R ⟨i, a⟩ => by
    obtain ⟨s, hs, f⟩ := h i R a
    exact ⟨s, hs, fun R' e => ⟨i, f _ e⟩⟩

theorem aux_lem_3486 {p : Prop} (h : p → subringFinsetDef P) : subringFinsetDef fun R => p → P R := by
  by_cases e : p
  · exact aux_lem_17645 (h e) (by simp [e])
  · exact aux_lem_17645 (subring_lem_3 True) (by simp [e])

theorem mem_of_subring_finset_lem {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, subringFinsetDef (P i)) :
    subringFinsetDef fun R => ∀ i ∈ T, P i R := by
  induction T using Finset.induction_on with
  | empty => exact aux_lem_17645 (subring_lem_3 True) (by simp)
  | insert i T _ ih => exact aux_lem_17645 (aux_lem_16607 (h i) ih) (by simp)

theorem of_subring_finset_lem {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, subringFinsetDef (P i))
    (h' : ∀ i ∉ T, ∀ R, P i R) : subringFinsetDef fun R => ∀ i, P i R :=
  aux_lem_17645 (mem_of_subring_finset_lem T h) fun R => ⟨fun a i _ => a i, fun a i => if e : i ∈ T then a i e else h' i e R⟩

theorem of_subring_lem_9 {ι : Type} [Fintype ι] {P : ι → Subring K → Prop} (h : ∀ i, subringFinsetDef (P i)) :
    subringFinsetDef fun R => ∀ i, P i R := of_subring_finset_lem Finset.univ h (by simp)

theorem aux_lem_16031 (s : Set L) (y : L) : subringFinsetDef fun R : Subring K => y ∈ gen R s := fun R h => by
  have two : ∀ {x y z : L}, (∀ C : Subring L, x ∈ C → y ∈ C → z ∈ C) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → x ∈ gen R' s) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → y ∈ gen R' s) →
      ∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → z ∈ gen R' s := by
    rintro x y z H ⟨t, ht, f⟩ ⟨t', ht', f'⟩
    refine ⟨t ∪ t', by simp [ht, ht'], fun R' e => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at e
    exact H _ (f _ e.1) (f' _ e.2)
  induction h using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨{a}, by simpa, fun _ e => alg_hom_mem_of_subring_lem (by simpa using e)⟩
    · exact ⟨∅, by simp, fun _ _ => aux_sym_6336 hx⟩
  | zero => exact ⟨∅, by simp, fun _ _ => zero_mem _⟩
  | one => exact ⟨∅, by simp, fun _ _ => one_mem _⟩
  | add x y _ _ hx hy => exact two (fun _ => add_mem) hx hy
  | neg x _ hx => exact two (fun _ a _ => neg_mem a) hx hx
  | mul x y _ _ hx hy => exact two (fun _ => mul_mem) hx hy

theorem aux_iff_lem_1041 (C : Subring L) (x : L) :
    IsIntegral C x ↔ ∃ p : L[X], (p.Monic ∧ p.eval x = 0) ∧ ∀ i, p.coeff i ∈ C := by
  constructor
  · rintro ⟨p, hp, e⟩
    exact ⟨p.map (algebraMap C L), ⟨hp.map _, by rwa [eval_map]⟩, fun i => by rw [coeff_map]; exact (p.coeff i).2⟩
  · rintro ⟨p, ⟨hp, e⟩, hc⟩
    have : p ∈ lifts (algebraMap C L) := (lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
    obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic this hp
    exact ⟨q, hq, by rwa [eval_map] at e⟩

theorem subring_mem_lem_2 (φ y : L) : subringFinsetDef fun R : Subring K => y ∈ aux_sym_2147 R φ :=
  aux_lem_17645 (exists_of_subring_lem_3 fun p : L[X] => aux_lem_16607 (subring_lem_3 _) (of_subring_finset_lem p.support (fun i => aux_lem_16031 {φ} (p.coeff i))
    fun i hi R => by rw [notMem_support_iff.1 hi]; exact zero_mem _)) fun _ => iff_of_subring_lem_4.trans (aux_iff_lem_1041 _ _)

theorem subring_lem_4 (s : Set L) (y : L) : subringFinsetDef fun R : Subring K => subringDef_37 (gen R s) y :=
  aux_lem_16607 (subring_lem_3 _) (aux_lem_16607 (aux_lem_16031 _ _) (aux_lem_16031 _ _))

theorem subring_lem_2 (y : K) : subringFinsetDef fun R : Subring K => subringDef_37 R y :=
  aux_lem_16607 (subring_lem_3 _) (aux_lem_16607 (aux_mem_lem_1520 _) (aux_mem_lem_1520 _))

theorem coeff_lem_7 (p : K[X][Y]) : subringFinsetDef fun R : Subring K => ∀ i j, (p.coeff i).coeff j ∈ R :=
  of_subring_finset_lem p.support (fun i => of_subring_finset_lem (p.coeff i).support (fun _ => aux_mem_lem_1520 _)
    fun j hj R => by rw [notMem_support_iff.1 hj]; exact zero_mem _)
    fun i hi R j => by rw [notMem_support_iff.1 hi]; exact zero_mem _

theorem aux_lem_13066 {n : ℕ} (e : Fin n → L) (y : L) : subringFinsetDef fun R : Subring K => AuxNs1362 R e y :=
  exists_of_subring_lem_3 fun _ => aux_lem_16607 (of_subring_lem_9 fun _ => aux_mem_lem_1520 _) (subring_lem_3 _)

theorem aux_lem_20445 (h : subringFinsetDef P) (a : ∀ R, P' R → P R) (b : ∀ R R', P' R → P R' → P' R') : subringFinsetDef P' := fun R e => by
  obtain ⟨s, hs, f⟩ := h R (a R e)
  exact ⟨s, hs, fun R' e' => b R R' e (f _ e')⟩

variable {m : ℕ} (Q : Fin m → aux_sym_360 K L)

theorem subring_lem_5 (c : AuxStruct121 K L m) : subringFinsetDef fun R : Subring K => c.aux_sym_8606 R Q := by
  have h1 : subringFinsetDef fun R : Subring K => ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R :=
    aux_lem_17645 (aux_lem_16607 (coeff_lem_7 c.G) (coeff_lem_7 c.h)) (by simp [forall_and])
  have h2 : subringFinsetDef fun R : Subring K =>
      ∃ p ∈ ({aux_decl_278 c.G, derivative c.G, aux_sym_5764 c.G} : Set K[X][Y]), subringDef_37 (c.ring R) (c.val p) :=
    exists_of_subring_lem_3 fun _ => aux_lem_16607 (subring_lem_3 _) (subring_lem_4 _ _)
  have h3 : subringFinsetDef fun R : Subring K => ∀ j, c.aux_sym_6215 = some j → subringDef_37 (c.ring R) (c.val (derivative c.G)) ∧
      (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
      (c.z - algebraMap K L ((Q j).ev c.z)) / c.aux_decl_124 Q ∈ c.ring R :=
    of_subring_lem_9 fun j => aux_lem_3486 fun _ => aux_lem_16607 (subring_lem_4 _ _) (aux_lem_16607 (of_subring_finset_lem {c.φ, c.z, (c.val c.h)⁻¹}
      (fun _ => aux_lem_3486 fun _ => aux_lem_16607 (subring_lem_3 _) (aux_mem_lem_1520 _)) fun y hy _ h => absurd (by simpa using h) hy)
      (aux_lem_16031 _ _))
  exact aux_lem_20445 (aux_lem_16607 h1 (aux_lem_16607 h2 h3)) (fun _ h => ⟨h.coeff, h.nodal, h.point⟩) fun _ _ h a =>
    ⟨h.tr, h.monic, h.degree, h.root, h.top, a.1, h.ne, a.2.1, h.off, a.2.2⟩

theorem subring_of_derivation_lem (d : Derivation K L L) (k : ℕ) (Δ : aux_sym_2482 K L m) :
    subringFinsetDef fun R : Subring K => Δ.aux_sym_8606 R Q d k := by
  have h1 : subringFinsetDef fun R : Subring K => ∀ b, AuxNs1362 R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b :=
    of_subring_lem_9 fun _ => aux_lem_16607 (aux_lem_13066 _ _) (aux_lem_16031 _ _)
  have h2 : subringFinsetDef fun R : Subring K => ∀ b i, Δ.e i / Δ.u b ∈ aux_sym_2147 R (Δ.φ b) :=
    of_subring_lem_9 fun _ => of_subring_lem_9 fun _ => subring_mem_lem_2 _ _
  have h3 : subringFinsetDef fun R : Subring K => ∀ b, ∀ c ∈ Δ.aux_sym_10633 b, c.φ = Δ.φ b ∧ c.aux_sym_8606 R Q ∧ c.z ∈ Δ.ring R b ∧
      (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧ subringDef_37 (c.ring R) (Δ.u b / c.aux_decl_95 Q d ^ k) :=
    of_subring_lem_9 fun _ => mem_of_subring_finset_lem _ fun c => aux_lem_16607 (subring_lem_3 _) (aux_lem_16607 (subring_lem_5 Q c) (aux_lem_16607 (aux_lem_16031 _ _)
      (aux_lem_16607 (of_subring_lem_9 fun _ => aux_lem_16031 _ _) (subring_lem_4 _ _))))
  have h4 : subringFinsetDef fun R : Subring K => ∀ b, ∃ β : AuxStruct121 K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧
      ∑ c ∈ Δ.aux_sym_10633 b, β c * c.val c.h = 1 := by
    refine of_subring_lem_9 fun b => aux_lem_17645 (exists_of_subring_lem_3 fun β : AuxStruct121 K L m → L => aux_lem_16607 (mem_of_subring_finset_lem (Δ.aux_sym_10633 b)
      fun c => aux_lem_16031 (Set.range fun i => Δ.e i / Δ.u b) (β c))
      (subring_lem_3 (∑ c ∈ Δ.aux_sym_10633 b, β c * c.val c.h = 1))) fun R => ⟨fun ⟨β, a, e⟩ => ⟨β, fun c _ => a c, e⟩, ?_⟩
    rintro ⟨β, a, e⟩
    refine ⟨fun c => if c ∈ Δ.aux_sym_10633 b then β c else 0, fun c => ?_, e ▸ Finset.sum_congr rfl fun c hc => by simp [hc]⟩
    beta_reduce
    split_ifs with hc
    exacts [a c hc, zero_mem _]
  refine aux_lem_20445 (aux_lem_16607 h1 (aux_lem_16607 h2 (aux_lem_16607 h3 (aux_lem_16607 h4 (aux_lem_16607 ?_ ?_)))))
    (fun _ h => ⟨h.mem, h.integral, h.aux_sym_7565, h.cover, h.discr, h.dual⟩) fun _ _ h a =>
    ⟨h.tr, h.indep, h.span, a.1, a.2.1, h.normal, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2⟩
  · exact of_subring_lem_9 fun _ => exists_of_subring_lem_3 fun _ => exists_of_subring_lem_3 fun _ => exists_of_subring_lem_3 fun _ =>
      aux_lem_16607 (of_subring_lem_9 fun _ => aux_lem_16031 _ _) (aux_lem_16607 (subring_lem_3 _) (subring_lem_2 _))
  · exact exists_of_subring_lem_3 fun _ => exists_of_subring_lem_3 fun _ => exists_of_subring_lem_3 fun _ =>
      aux_lem_16607 (of_subring_lem_9 fun _ => aux_lem_16031 _ _) (aux_lem_16607 (subring_lem_3 _) (subring_lem_2 _))

end aux_sym_5167.AuxNs99.AuxNs3731
