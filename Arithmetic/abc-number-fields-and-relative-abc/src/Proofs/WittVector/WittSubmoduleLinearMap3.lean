import Proofs.WittVector.WittMatrixDet18

open Filter
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs3538
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem of_zmod_lem_211 {N : ℕ} {x : ZMod (p ^ (m + 1))} (h : (N : ZMod (p ^ (m + 1))) = x) :
    (p : AuxNs265 p) ^ (m + 1) ∣ (x.val : AuxNs265 p) - N := by
  have e : x.val ≡ N [MOD p ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h]
  have d := map_dvd (Int.castRingHom (AuxNs265 p)) e.symm.dvd
  simpa using d

theorem of_coeff_lem_17 (z : AuxNs265 p) (h : z.coeff 0 = 0) : (p : AuxNs265 p) ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
  cases n with
  | zero => exact absurd (by simpa using h) hb
  | succ n => exact ⟨(p : AuxNs265 p) ^ n * b, by ring⟩

theorem aux_lem_16472 (x : AuxNs265 p) (n : ℕ) : ∃ L : List (ℕ × aux_sym_7932 p),
    (p : AuxNs265 p) ^ n ∣ x - (L.map fun d =>
        (p : AuxNs265 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := of_coeff_lem_17 (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
          WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : AuxNs265 p) ^ n * hy

theorem aux_lem_30720 (v : AuxNs5926 p) : v.aux_decl_141 (m + 1) v := fun l => by simp

theorem aux_lem_413 {v v' : AuxNs5926 p} (h : v.aux_decl_141 (m + 1) v') : v'.aux_decl_141 (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)

theorem aux_lem_1299 {v v' v'' : AuxNs5926 p} (h : v.aux_decl_141 (m + 1) v') (h' : v'.aux_decl_141 (m + 1) v'') :
    v.aux_decl_141 (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)

theorem aux_lem_2781 {v v' w w' : AuxNs5926 p} (h : v.aux_decl_141 (m + 1) v') (h' : w.aux_decl_141 (m + 1) w') :
    (v + w).aux_decl_141 (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)

theorem aux_lem_10057 (c : AuxNs265 p) {v v' : AuxNs5926 p} (h : v.aux_decl_141 (m + 1) v') :
    (c • v).aux_decl_141 (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem aux_eq_lem_15243 (a : aux_sym_7019 p m) (l : ℕ) : auxDef_546 a l = ((a l).val : AuxNs265 p) := rfl

theorem list_eq_zero_lem_2 : wittListSumDef ([] : List (aux_sym_7019 p m × aux_sym_7932 p)) = 0 := rfl

theorem witt_eq_of_list_lem_3 (x : aux_sym_7019 p m × aux_sym_7932 p) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    wittListSumDef (x :: u) = WittVector.teichmuller p x.2 • auxDef_546 x.1 + wittListSumDef u := by
  simp [wittListSumDef]

theorem of_list_lem_62 (u u' : List (aux_sym_7019 p m × aux_sym_7932 p)) : wittListSumDef (u ++ u') =
    wittListSumDef u + wittListSumDef u' := by
  simp [wittListSumDef]

def zmodListDef (l : ℕ) (L : List (ℕ × aux_sym_7932 p)) : List (aux_sym_7019 p m × aux_sym_7932 p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • aux_sym_253 l, d.2)

theorem witt_finsupp_lem_2 (l : ℕ) (L : List (ℕ × aux_sym_7932 p)) : wittListSumDef (zmodListDef (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : AuxNs265 p)).sum := by
  induction L with
  | nil => simp [zmodListDef, list_eq_zero_lem_2]
  | cons d L ih =>
    rw [zmodListDef, List.map_cons, witt_eq_of_list_lem_3, ← zmodListDef, ih, List.map_cons, List.sum_cons,
        Finsupp.single_add]
    congr 1
    simp only [auxDef_546, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem eq_zero_of_list_lem_25 {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × aux_sym_7932 p)) : ∀ y ∈ zmodListDef (m := m) l L,
    y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem witt_zmod_of_list_lem (L : List (ℕ × aux_sym_7932 p)) : (p : AuxNs265 p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 *
        (((p : ZMod (p ^ (m + 1))) ^ d.1).val : AuxNs265 p)).sum -
      (L.map fun d => (p : AuxNs265 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := of_zmod_lem_211 (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1)
        (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : AuxNs265 p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : AuxNs265 p) -
        (p : AuxNs265 p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : AuxNs265 p) - (p :
            AuxNs265 p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _

theorem finsupp_list_exists_lem (l : ℕ) (x : AuxNs265 p) : ∃ L : List (ℕ × aux_sym_7932 p),
    (wittListSumDef (zmodListDef (m := m) l L)).aux_decl_141 (m + 1) (Finsupp.single l x) := by
  obtain ⟨L, hL⟩ := aux_lem_16472 x (m + 1)
  refine ⟨L, fun l' => ?_⟩
  rw [witt_finsupp_lem_2]
  by_cases e : l' = l
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have h := dvd_sub (witt_zmod_of_list_lem (m := m) L) hL
    rwa [sub_sub_sub_cancel_right] at h
  · simp [Ne.symm e]

theorem aux_lem_5379 (w : AuxNs5926 p) (hw : w 0 = 0) : ∃ u : List (aux_sym_7019 p m × aux_sym_7932 p),
    (∀ y ∈ u, y.1 0 = 0) ∧
    (wittListSumDef u).aux_decl_141 (m + 1) w := by
  revert hw
  refine Finsupp.induction w (fun _ => ⟨[], by simp, by rw [list_eq_zero_lem_2]; exact aux_lem_30720 _⟩) ?_
  intro l x f hl hx ih hw
  have aux_sym_706 : f 0 = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    · left
      simpa [Finsupp.single_apply, Ne.symm h] using hw
  have h_step_17229 : l ≠ 0 := by
    rintro rfl
    apply hx
    simpa [Finsupp.notMem_support_iff.1 hl] using hw
  obtain ⟨u, hu, hc⟩ := ih (aux_sym_706.resolve_right h_step_17229)
  obtain ⟨L, hL⟩ := finsupp_list_exists_lem (m := m) l x
  refine ⟨zmodListDef l L ++ u, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h | h
    · exact eq_zero_of_list_lem_25 h_step_17229 L y h
    · exact hu y h
  · rw [of_list_lem_62]
    exact aux_lem_2781 hL hc

theorem aux_lem_15756 (g : aux_sym_2902 p m) (v v' : AuxNs5926 p) : sumDef_236 g (v + v') =
    sumDef_236 g v + sumDef_236 g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem aux_lem_31192 (g : aux_sym_2902 p m) (c : AuxNs265 p) (v : AuxNs5926 p) : sumDef_236 g (c • v) =
    c • sumDef_236 g v := by
  rw [sumDef_236, Finsupp.sum_smul_index' fun k => zero_smul (AuxNs265 p) (auxDef_546 (g.1 (aux_sym_253 k))), sumDef_236,
      Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem aux_lem_33315 (g : aux_sym_2902 p m) (v v' : AuxNs5926 p) : sumDef_236 g (v - v') =
    sumDef_236 g v - sumDef_236 g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem sum_eq_lem_542 (g : aux_sym_2902 p m) (v : AuxNs5926 p) (l : ℕ) :
    sumDef_236 g v l = v.sum fun k x => x * auxDef_546 (g.1 (aux_sym_253 k)) l := by
  rw [sumDef_236, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem aux_lem_19525 (g : aux_sym_2902 p m) {v v' : AuxNs5926 p} (h : v.aux_decl_141 (m + 1) v') :
    (sumDef_236 g v).aux_decl_141 (m + 1) (sumDef_236 g v') := fun l => by
  rw [← Finsupp.sub_apply, ← aux_lem_33315, sum_eq_lem_542, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem aux_lem_32360 (g : aux_sym_2902 p m) (a : aux_sym_7019 p m) :
    (sumDef_236 g (auxDef_546 a)).aux_decl_141 (m + 1) (auxDef_546 (g.1 a)) :=
  fun l => by
    have hs : (auxDef_546 a).support ⊆ a.support := Finsupp.support_mapRange
    rw [sum_eq_lem_542, Finsupp.sum_of_support_subset _ hs _ fun k _ =>
        zero_mul (auxDef_546 (g.1 (aux_sym_253 k)) l), aux_eq_lem_15243]
    simp only [aux_eq_lem_15243]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (aux_sym_253 k) l).val : ℕ) : ZMod (p ^ (m + 1))) =
        g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := of_zmod_lem_211 key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h

theorem of_list_lem_11 (g : aux_sym_2902 p m) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    (sumDef_236 g (wittListSumDef u)).aux_decl_141 (m + 1) (wittListSumDef (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [list_eq_zero_lem_2, List.map_nil, list_eq_zero_lem_2, sumDef_236, Finsupp.sum_zero_index]
    exact aux_lem_30720 _
  | cons x u ih =>
    rw [witt_eq_of_list_lem_3, aux_lem_15756, aux_lem_31192, List.map_cons, witt_eq_of_list_lem_3]
    exact aux_lem_2781 (aux_lem_10057 _ (aux_lem_32360 g x.1)) ih

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_198 {g : aux_sym_2902 p m} (hH : aux_sym_192 g (hyp 1 0) = hyp 1 0) {v : aux_sym_7019 p m}
    (aux_sym_6589 : v 0 = 0) : g.1 v 0 = 0 :=
  aux_iff_lem_1533.1 (hH.le (Submodule.mem_map_of_mem (aux_iff_lem_1533.2 aux_sym_6589)))

omit [Fact p.Prime] in
theorem aux_lem_584 {g : aux_sym_2902 p m} (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) (v : aux_sym_7019 p m) : g.1 v =
    v 0 • aux_sym_253 0 + g.1 (v.erase 0) := by
  conv_lhs => rw [← Finsupp.single_add_erase 0 v]
  rw [map_add, ← Finsupp.smul_single_one, map_smul, hg]

omit [Fact p.Prime] in
theorem aux_eq_lem_12491 {g : aux_sym_2902 p m} (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) (hH : aux_sym_192 g (hyp 1 0) = hyp 1 0) (u : aux_sym_7019 p m) :
    g * aux_sym_6009 0 u = aux_sym_6009 0 (g.1 u) * g := by
  have off : ∀ v : aux_sym_7019 p m, g.1 (v.erase 0) 0 = 0 :=
      fun v => aux_eq_zero_lem_198 hH Finsupp.erase_same
  have zero : ∀ v : aux_sym_7019 p m, g.1 v 0 = v 0 := fun v => by
    rw [aux_lem_584 hg v, Finsupp.add_apply, off, add_zero, Finsupp.smul_apply, smul_eq_mul]
    simp
  have erase : (g.1 u).erase 0 = g.1 (u.erase 0) := by
    rw [aux_lem_584 hg u, Finsupp.erase_add,
        Finsupp.erase_of_notMem_support (f := g.1 (u.erase 0)) (by simpa using off u)]
    simp
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change g.1 ((aux_sym_6009 0 u).1 v) = (aux_sym_6009 0 (g.1 u)).1 (g.1 v)
  rw [aux_eq_lem_14912, aux_eq_lem_14912, map_add, map_smul, zero, erase]

section Action
variable {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ) {g : aux_sym_2902 p m}

theorem aux_eq_lem_4781 (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) (hH : aux_sym_192 g (hyp 1 0) = hyp 1 0) (u : aux_sym_7019 p m) (D : ℕ)
    (t : aux_sym_7932 p) :
    X.a g * X.aux_sym_9676 0 u D t = X.aux_sym_9676 0 (g.1 u) D t * X.a g := by
  have fix : X.auxDef_9838 g (X.aux_sym_1545 0) = X.aux_sym_1545 0 := by
    rw [← X.aux_eq_lem_9714, X.aux_eq_lem_7777 hH (u := 0) (by simpa using hg) 0]
    simp
  have comm : ∀ s : (aux_sym_7932 p)ˣ, X.a g * auxDef_4375 ((X.aux_sym_1545 0).tor p D s) =
      auxDef_4375 ((X.aux_sym_1545 0).tor p D s) * X.a g :=
    fun s => by rw [X.aux_eq_lem_7418, fix]
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨s, rfl⟩
  · rw [X.aux_sym_10530, X.aux_sym_10530, mul_one, one_mul]
  · simp only [AuxNs2134.aux_sym_9676, s.ne_zero, dite_false, Units.mk0_val]
    rw [← map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (X.a g), comm, mul_assoc, ← mul_assoc (X.a g) (X.a (aux_sym_6009 0 u)), ← map_mul,
        aux_eq_lem_12491 hg hH,
      map_mul, mul_assoc, comm]

theorem eq_of_list_lem_9 (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) (hH : aux_sym_192 g (hyp 1 0) = hyp 1 0) (u : List (aux_sym_7019 p m × aux_sym_7932 p))
    (D : ℕ) :
    X.a g * X.aux_sym_10449 D u = X.aux_sym_10449 D (u.map fun x => (g.1 x.1, x.2)) * X.a g := by
  induction u with
  | nil => simp [AuxNs2134.aux_sym_10449]
  | cons x u ih =>
    simp only [AuxNs2134.aux_sym_10449, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, aux_eq_lem_4781 X hg hH, mul_assoc, ih, mul_assoc]

theorem eq_of_list_lem_120 (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) (hH : aux_sym_192 g (hyp 1 0) = hyp 1 0) (u : List (aux_sym_7019 p m × aux_sym_7932 p))
    (D : ℕ) :
    X.a g • X.aux_sym_9569 D u = X.aux_sym_9569 D (u.map fun x => (g.1 x.1, x.2)) := by
  rw [AuxNs2134.aux_sym_9569, AuxNs2134.aux_sym_9569, ← mul_smul, eq_of_list_lem_9 X hg hH, mul_smul,
      X.aux_eq_lem_3935 g (.inl (Submodule.fg_span_singleton _))]
  congr 2
  rw [aux_sym_192, Submodule.map_span, Set.image_singleton]
  simp [hg]

end Action

def listDef_76 (a : ℕ) (t : aux_sym_7932 p) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) : List (aux_sym_7019 p m × aux_sym_7932 p) :=
  u.flatMap fun x => [(x.1 - x.1 a • aux_sym_253 a, x.2), (x.1 a • aux_sym_253 a, t * x.2)]

theorem eq_zero_of_list_lem_19 {a : ℕ} (ha : a ≠ 0) (t : aux_sym_7932 p) {u : List (aux_sym_7019 p m × aux_sym_7932 p)}
    (hu : ∀ x ∈ u, x.1 0 = 0) :
    ∀ x ∈ listDef_76 a t u, x.1 0 = 0 := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [hu y hy, Ne.symm ha]

theorem witt_eq_of_list_lem_2 (a : ℕ) (t : aux_sym_7932 p) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) (l : ℕ) :
    wittListSumDef (listDef_76 a t u) l = if l =
        a then WittVector.teichmuller p t * wittListSumDef u l else wittListSumDef u l := by
  induction u with
  | nil => simp [listDef_76, list_eq_zero_lem_2]
  | cons x u ih =>
    rw [listDef_76, List.flatMap_cons, ← listDef_76, of_list_lem_62, witt_eq_of_list_lem_3, witt_eq_of_list_lem_3,
        list_eq_zero_lem_2,
      witt_eq_of_list_lem_3]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, aux_eq_lem_15243, ih, map_mul,
        add_zero]
    by_cases e : l = a
    · subst e
      simp only [↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [e]

theorem witt_of_list_lem {a : ℕ} (t : aux_sym_7932 p) {u : List (aux_sym_7019 p m × aux_sym_7932 p)} {w : AuxNs5926 p}
    (h : (wittListSumDef u).aux_decl_141 (m + 1) w) :
    (wittListSumDef (listDef_76 a t u)).aux_decl_141 (m + 1) (w.update a (WittVector.teichmuller p t * w a)) :=
        fun l => by
  rw [witt_eq_of_list_lem_2, Finsupp.update_apply]
  split_ifs with e
  · subst e
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h l) _
  · exact h l

def auxDef_3298 (u : List (aux_sym_7019 p m × aux_sym_7932 p)) : AuxNs2790 p m ℕ :=
  u.map fun x => (x.1, fun i => auxDef_13542 i x.2)

def listSumDef_5 (a : ℕ) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) : aux_sym_3974 (ℕ → aux_sym_7932 p) :=
  (u.map fun x => ((x.1 a).val : ℤ) • aux_sym_1028 fun i => auxDef_13542 i x.2).sum

def auxDef_5016 (a : ℕ) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) : AuxNs54 p m ℕ :=
  aux_sym_98 (u.map fun x => (x.1 - x.1 a • aux_sym_253 a, fun i => auxDef_13542 i x.2))

theorem eq_of_zmod_lem_148 (c : ZMod (p ^ (m + 1))) (v : aux_sym_7019 p m) : ((c.val : ℤ)) • v = c • v := by
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem eq_of_list_lem_114 (a : ℕ) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    aux_sym_98 (auxDef_3298 u) = aux_sym_10448 (listSumDef_5 a u) (aux_sym_253 a) + auxDef_5016 a u := by
  induction u with
  | nil => simp [auxDef_3298, listSumDef_5, auxDef_5016, aux_sym_98, aux_lem_18898]
  | cons x u ih =>
    simp only [auxDef_3298, listSumDef_5, auxDef_5016, List.map_cons, List.sum_cons, finsupp_eq_lem_88] at ih ⊢
    rw [ih, aux_lem_6893, finsupp_eq_lem_105, eq_of_zmod_lem_148]
    have e : (Finsupp.single (fun i => auxDef_13542 i x.2) x.1 : AuxNs54 p m ℕ) =
        Finsupp.single (fun i => auxDef_13542 i x.2) (x.1 a • aux_sym_253 a) +
          Finsupp.single (fun i => auxDef_13542 i x.2) (x.1 - x.1 a • aux_sym_253 a) := by
      rw [← Finsupp.single_add, add_sub_cancel]
    rw [e]
    abel

theorem eq_zero_of_list_lem_20 (a : ℕ) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) (s : ℕ → aux_sym_7932 p) :
    auxDef_5016 a u s a = 0 := by
  classical
  induction u with
  | nil => simp [auxDef_5016, aux_sym_98]
  | cons x u ih =>
    simp only [auxDef_5016, List.map_cons, finsupp_eq_lem_88] at ih ⊢
    rw [Finsupp.add_apply, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp

theorem aux_lem_15256 (D : ℕ) (t s : aux_sym_7932 p) : auxDef_13542 D (t * s) =
    auxDef_13542 D t * auxDef_13542 D s :=
  map_mul _ t s

theorem aux_eq_lem_16399 (r s : ℕ → aux_sym_7932 p) (z : ℤ) : aux_sym_1028 r * (z • aux_sym_1028 s) = z • aux_sym_1028 (r * s) := by
  rw [mul_smul_comm, aux_sym_1028, aux_sym_1028, aux_sym_1028, MonoidAlgebra.single_mul_single, one_mul]

theorem of_list_lem_21 (a : ℕ) (t : (aux_sym_7932 p)ˣ) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    aux_sym_98 (auxDef_3298 (listDef_76 a (t : aux_sym_7932 p) u)) =
      aux_sym_10448 ((aux_sym_1028 fun i => ((auxDef_10369 i t : (aux_sym_7932 p)ˣ) : aux_sym_7932 p)) * listSumDef_5 a u)
               (aux_sym_253 a) + auxDef_5016 a u := by
  induction u with
  | nil => simp [auxDef_3298, listDef_76, listSumDef_5, auxDef_5016, aux_sym_98, aux_lem_18898]
  | cons x u ih =>
    have e : (fun i => auxDef_13542 i ((t : aux_sym_7932 p) * x.2)) =
        (fun i => ((auxDef_10369 i t : (aux_sym_7932 p)ˣ) : aux_sym_7932 p)) * fun i => auxDef_13542 i x.2 :=
      funext fun i => aux_lem_15256 i _ _
    simp only [auxDef_3298, listDef_76, listSumDef_5, auxDef_5016, List.flatMap_cons, List.map_append,
        List.map_cons,
      List.map_nil, List.sum_cons, aux_eq_lem_8079, finsupp_eq_lem_88] at ih ⊢
    rw [ih, mul_add, aux_lem_6893, aux_eq_lem_16399, finsupp_eq_lem_105, eq_of_zmod_lem_148, ← e, show aux_sym_98 ([] : AuxNs2790 p m ℕ) =
        0 from rfl]
    abel

section Points
variable {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} (X : AuxNs2134 m Ω κ)

def auxDef_7152 (u : List (aux_sym_7019 p m × aux_sym_7932 p)) (D : ℕ) : Ω.F := X.aux_sym_9569 D (listDef_31 D u)

def listDef_8 (w : AuxNs5926 p) (y : Ω.F) : Prop :=
  ∃ u : List (aux_sym_7019 p m × aux_sym_7932 p), (∀ x ∈ u, x.1 0 = 0) ∧
  (wittListSumDef u).aux_decl_141 (m + 1) w ∧ eventuallyFilterDef_6 p (auxDef_7152 X u) y

def auxDef_3635 (w : AuxNs5926 p) : Ω.F := @Classical.epsilon _ ⟨X.ζ ⊥⟩ (listDef_8 X w)

omit [Fact p.Prime] in
theorem of_eventually_filter_lem_23 {L : Type} [aux_sym_7861 L] {x x' : ℕ → aux_sym_6440 L} {y : aux_sym_6440 L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, aux_sym_7087 (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : eventuallyFilterDef_6 p x' y) :
        eventuallyFilterDef_6 p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD => add_div c c' ((p : ℝ) ^ D) ▸ hD.1.trans hD.2⟩

theorem of_list_lem_49 (lim : AuxNs3848) (hcg : eventuallyFilterListDef X) (hca : eventuallyFilterListDef_2 X)
    (u : List (aux_sym_7019 p m × aux_sym_7932 p)) (w : AuxNs5926 p) (hu : ∀ x ∈ u, x.1 0 = 0)
    (hw : (wittListSumDef u).aux_decl_141 (m + 1) w) :
    eventuallyFilterDef_6 p (auxDef_7152 X u) (auxDef_3635 X w) := by
  obtain ⟨y, hy⟩ := (lim p Ω (auxDef_7152 X u)).1 (hca u)
  obtain ⟨u', hu', hw', hl⟩ := Classical.epsilon_spec (p := listDef_8 X w) ⟨y, u, hu, hw, hy⟩
  exact of_eventually_filter_lem_23 (hcg u u' hu hu' (aux_lem_1299 hw (aux_lem_413 hw'))) hl

theorem aux_eq_lem_15639 (lim : AuxNs3848) (hcg : eventuallyFilterListDef X) (hca : eventuallyFilterListDef_2 X) (g : aux_sym_2902 p m)
    (w : AuxNs5926 p)
    (hw : w 0 = 0) (hg : g.1 (aux_sym_253 0) = aux_sym_253 0) (hH : aux_sym_192 g (hyp 1 0) = hyp 1 0) :
    X.a g • auxDef_3635 X w = auxDef_3635 X (sumDef_236 g w) := by
  obtain ⟨u, hu, hc⟩ := aux_lem_5379 (m := m) w hw
  have hu' : ∀ x ∈ u.map (fun x => (g.1 x.1, x.2)), x.1 0 = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact aux_eq_zero_lem_198 hH (hu y hy)
  have aux_sym_864 : eventuallyFilterDef_6 p (auxDef_7152 X (u.map fun x => (g.1 x.1, x.2)))
      (X.a g • auxDef_3635 X w) := by
    obtain ⟨c, hc'⟩ := of_list_lem_49 X lim hcg hca u w hu hc
    refine ⟨c, hc'.mono fun D hD => ?_⟩
    have e : auxDef_7152 X (u.map fun x => (g.1 x.1, x.2)) D = X.a g • auxDef_7152 X u D := by
      rw [auxDef_7152, auxDef_7152, eq_of_list_lem_120 X hg hH]
      simp [listDef_31, List.map_map, Function.comp_def]
    rw [e]
    exact hD.smul _
  exact (lim p Ω _).2.1 _ _ aux_sym_864 (of_list_lem_49 X lim hcg hca _ _ hu'
    (aux_lem_1299 (aux_lem_413 (of_list_lem_11 g u)) (aux_lem_19525 g hc)))

theorem eventually_filter_exists_of_list_lem_2 {a : ℕ} (ha : a ≠ 0) (t : (aux_sym_7932 p)ˣ) (u : List (aux_sym_7019 p m × aux_sym_7932 p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, aux_sym_7087 (auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • auxDef_7152 X u D)
      (auxDef_7152 X (listDef_76 a (t : aux_sym_7932 p) u) D) (c / (p : ℝ) ^ D) := by
  have s₁ := (X.aux_lem_13772 (auxDef_3298 u)).smul fun D i => auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 i t))
  rw [eq_of_list_lem_114 a u] at s₁
  have s₂ := X.aux_lem_23318 ha (listSumDef_5 a u) (eq_zero_of_list_lem_20 a u) fun i => auxDef_10369 i t
  have s₃ := X.aux_lem_13772 (auxDef_3298 (listDef_76 a (t : aux_sym_7932 p) u))
  rw [of_list_lem_21 a t u] at s₃
  obtain ⟨c, hc⟩ := s₁.trans (s₂.trans s₃.symm)
  have e : ∀ v : List (aux_sym_7019 p m × aux_sym_7932 p), ∀ D, X.aux_decl_298 (auxDef_3298 v) D D = auxDef_7152 X v D :=
      fun v D => by
    simp [AuxNs2134.aux_decl_298, AuxNs2790.at, auxDef_3298, auxDef_7152, listDef_31, List.map_map, Function.comp_def]
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have h := hD D
  simp only at h
  rwa [e, e] at h

theorem witt_lem_60 (lim : AuxNs3848) (hcg : eventuallyFilterListDef X) (hca : eventuallyFilterListDef_2 X) {a : ℕ}
    (t : (aux_sym_7932 p)ˣ)
    (w : AuxNs5926 p) (ha : a ≠ 0) (hw : w 0 = 0) :
    eventuallyFilterDef_6 p (fun D => auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • auxDef_3635 X w)
      (auxDef_3635 X (w.update a (WittVector.teichmuller p (t : aux_sym_7932 p) * w a))) := by
  obtain ⟨u, hu, hc⟩ := aux_lem_5379 (m := m) w hw
  obtain ⟨c₁, h₁⟩ := of_list_lem_49 X lim hcg hca u w hu hc
  obtain ⟨c₂, h₂⟩ := eventually_filter_exists_of_list_lem_2 X ha t u
  obtain ⟨c₃, h₃⟩ := of_list_lem_49 X lim hcg hca _ _ (eq_zero_of_list_lem_19 ha _ hu)
      (witt_of_list_lem (t : aux_sym_7932 p) hc)
  refine ⟨c₁ + c₂ + c₃, (h₁.and (h₂.and h₃)).mono fun D hD => ?_⟩
  have h := ((hD.1.smul (auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)))).symm.trans hD.2.1).trans hD.2.2
  rwa [← add_div, ← add_div] at h

end Points

end AuxNs3538

open AuxNs3538 in
theorem aux_lem_17540 : AuxNs3538 := by
  intro lim p _ m Ω κ X _ hcg hca
  exact ⟨{ pt := auxDef_3635 X
           word := fun u w hu hw => of_list_lem_49 X lim hcg hca u w hu hw
           move := fun g w hw hg hH => aux_eq_lem_15639 X lim hcg hca g w hw hg hH
           aux_sym_2624 := fun a t w ha hw => witt_lem_60 X lim hcg hca t w ha hw }⟩

end aux_sym_5167.aux_sym_10058
