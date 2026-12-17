module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom25

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs272.Affine
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.AuxNs272.AuxNs5203
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

section affine
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s n : ℕ}

variable (p K s n) in
def optionDef_136 : aux_sym_3628 p (Option (Fin s)) (AuxNs536 K n (Fin s)) := fun o => o.elim 1 (aux_sym_3790 p _ K)

variable (K s n) in
abbrev optionDef_140 : Type := AuxStruct4 (AuxNs536 K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
abbrev auxDef_1230 : aux_sym_6310.aux_sym_6440 (optionDef_140 K s n) := aux_sym_6310.mvpolyFinsetFinsuppDef_3 _ fun v => -aux_sym_8158 p v

variable (p K s n) in
abbrev optionDef_85 : aux_sym_6310.aux_sym_6440 (optionDef_140 K s n) :=
  auxDef_10656 K (aux_sym_8158 p) fun v : aux_sym_384 (fun _ : Option (Fin s) => n) =>
    if v.1.1 = none then 0 else aux_sym_8158 p v

variable (K s) in
def aux_sym_8476 : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K := aeval fun o => o.elim 1 X

theorem finsupp_eq_lem_156 {ι : Type} {dep : ι → ℕ} (a : aux_sym_87 dep) :
    Finsupp.weight (fun v => -aux_sym_8158 p v) a = -Finsupp.weight (aux_sym_8158 p) a := by
  have h := finsupp_eq_lem_177 (-1) (aux_sym_8158 p) a
  simp only [neg_one_mul] at h
  exact h

theorem aux_mem_lem_2410 (f : optionDef_140 K s n) : f ∈ (auxDef_1230 p K s n).F 0 := by
  refine aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.2 fun a _ => ?_
  rw [finsupp_eq_lem_156]
  linarith [finsupp_le_lem_15 (p := p) a]

theorem finsupp_le_of_option_lem_2 {f : optionDef_140 K s n} {x : ℤ} (hf : f ∈ (auxDef_1230 p K s n).F x)
    {a : aux_sym_87 fun _ : Option (Fin s) => n} (ha : a ∈ f.support) : -x ≤ Finsupp.weight (aux_sym_8158 p) a := by
  have h1 := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 hf a ha
  rw [finsupp_eq_lem_156] at h1
  linarith

theorem alg_hom_mem_lem_55 (c : K) : algebraMap K (optionDef_140 K s n) c ∈ (auxDef_1230 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact aux_sym_6310.aux_mem_lem_2219 _ _

theorem alg_hom_mem_lem_65 (c : K) : algebraMap K (optionDef_140 K s n) c ∈ (optionDef_85 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact aux_mem_lem_2498 (aux_sym_6310.aux_mem_lem_2219 _ _)

theorem option_lem_2 (o : Option (Fin s)) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (auxDef_1230 p K s n) (-1) m (aux_sym_3790 p (fun _ : Option (Fin s) => n) (AuxNs536 K n (Fin s)) o) :=
  aux_lem_25494 _ o m fun v _ => by
    rw [neg_one_mul]
    exact aux_sym_6310.aux_mem_lem_2527 _ v

theorem option_lem_5 (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (optionDef_85 p K s n) 0 m (aux_sym_3790 p (fun _ : Option (Fin s) => n) (AuxNs536 K n (Fin s)) none) :=
  aux_lem_25494 _ none m fun v aux_sym_6589 => by
    have h := aux_mem_lem_874 (K := K) (wz := aux_sym_8158 (dep := fun _ : Fin s => n) p)
      (ws := fun v : aux_sym_384 (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else aux_sym_8158 p v) v
    simp only [aux_sym_6589, if_true] at h
    rw [zero_mul]
    exact h

theorem option_lem_15 (l : Fin s) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (optionDef_85 p K s n) 1 m (aux_sym_3790 p (fun _ : Option (Fin s) => n) (AuxNs536 K n (Fin s)) (some l)) :=
  aux_lem_25494 _ (some l) m fun v aux_sym_6589 => by
    have h := aux_mem_lem_874 (K := K) (wz := aux_sym_8158 (dep := fun _ : Fin s => n) p)
      (ws := fun v : aux_sym_384 (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else aux_sym_8158 p v) v
    simp only [aux_sym_6589, reduceCtorEq, if_false] at h
    rw [one_mul]
    exact h

theorem witt_ring_hom_lem_13 (w : WittVector p (AuxNs536 K n (Fin s))) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (auxDef_1230 p K s n) 0 m (WittVector.map (C : AuxNs536 K n (Fin s) →+* optionDef_140 K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact aux_sym_6310.aux_mem_lem_2219 _ _

theorem witt_ring_hom_lem_18 (l : Fin s) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (optionDef_85 p K s n) 1 m
      (WittVector.map (C : AuxNs536 K n (Fin s) →+* optionDef_140 K s n) (aux_sym_3790 p (fun _ : Fin s => n) K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine aux_mem_lem_2498 ?_
  by_cases hj : j < n
  · have hc : (aux_sym_3790 p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aux_sym_3790, hj]
    rw [hc]
    exact aux_sym_6310.aux_mem_lem_2527 (aux_sym_8158 p) _
  · have hc : (aux_sym_3790 p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [aux_sym_3790, hj]
    rw [hc]
    exact zero_mem _

theorem mem_of_option_lem_6 (hn : 0 < n) {A : AuxNs536 K n (Option (Fin s))} {c : ℕ} (hA : A ∈ submoduleDef_45 p _ K 1 c) :
    ev K _ (optionDef_136 p K s n) A ∈ submoduleDef_45 p _ K 1 c := by
  refine aux_mem_lem_1207 hn ?_ le_rfl
  unfold ev
  refine aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem _ (aux_sym_6310.aux_mono_lem_153 _) (fun a => ?_) (aux_sym_8158 p) _ _ A (fun v _ => ?_)
    fun a ha => finsupp_le_lem_20 hn (aux_sym_6919.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact aux_sym_6310.aux_mem_lem_2219 _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      show (1 : WittVector p (AuxNs536 K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact aux_sym_6310.aux_mono_lem_153 _ (by simp [aux_sym_8158]) (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_8158 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      show (aux_sym_3790 p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (aux_sym_3790 p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aux_sym_3790, hj]
      rw [hc]
      exact aux_sym_6310.aux_mem_lem_2527 (aux_sym_8158 p) _

theorem option_of_mvpoly_lem (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (optionDef_136 p K s n) (aux_sym_2528 p (fun _ : Option (Fin s) => n) K f) =
      aux_sym_2528 p (fun _ : Fin s => n) K (aux_sym_8476 K s f) := by
  have h : (ev K _ (optionDef_136 p K s n)).comp (aux_sym_2528 p (fun _ : Option (Fin s) => n) K) =
      (aux_sym_2528 p (fun _ : Fin s => n) K).comp (aux_sym_8476 K s) := by
    refine algHom_ext fun o => ?_
    have aux_sym_6589 : (aux_sym_3790 p (fun _ : Option (Fin s) => n) K o).coeff 0 = X (aux_sym_9444.aux_decl_417 (fun _ => hn) o) := by
      rw [← aux_sym_9444.coeff_lem_88 (p := p) (A := K) (aux_sym_9444.aux_decl_417 (fun _ => hn) o)]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aux_sym_2528, aeval_X, map_pow, aux_sym_6589, aux_lem_23598]
    cases o with
    | none => simp [aux_sym_9444.aux_decl_417, optionDef_136, aux_sym_8476]
    | some l => simp [aux_sym_9444.aux_decl_417, optionDef_136, aux_sym_8476, aux_sym_2528]
  exact DFunLike.congr_fun h f

theorem mvpoly_poly_eq_of_option_lem_10 (f : MvPolynomial (Option (Fin s)) K) :
    aux_sym_8476 K s f = Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : aux_sym_8476 K s = ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars K).comp
      (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [aux_sym_8476, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

theorem coeff_eq_lem_168 (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (aux_sym_8476 K s f).coeff m = ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [mvpoly_poly_eq_of_option_lem_10, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

theorem finsupp_eq_lem_101 (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option,
    Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem ne_zero_of_mvpoly_lem_4 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) :
    aux_sym_8476 K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (aux_sym_8476 K s f).coeff a.some = 0 := by simp [hz]
  rw [coeff_eq_lem_168] at hc
  rw [Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra aux_sym_8036
    have h1 := hf aux_sym_8036
    have h2 := hf ha
    rw [← hae, finsupp_eq_lem_101] at h2
    rw [finsupp_eq_lem_101] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot] <;> simp

theorem mvpoly_le_of_option_lem_10 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    (aux_sym_8476 K s f).totalDegree ≤ δ := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hc := mem_support_iff.1 hm
  rw [coeff_eq_lem_168] at hc
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have h1 := hf hi
  rw [finsupp_eq_lem_101] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem finset_finsupp_ne_zero_of_witt_lem {k N : ℕ} (hN : 0 < N) {Q : AuxNs536 K n (Fin s)} {Qs : AuxNs536 K n (Option (Fin s))}
    (aux_sym_446 : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : aux_sym_3628 p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : aux_sym_87 fun _ : Option (Fin s) => n) (hI : Finsupp.weight (aux_sym_8158 p) I < N) :
    ∃ (t : Finset (aux_sym_87 fun _ : Fin s => n)) (c : (aux_sym_87 fun _ : Fin s => n) → AuxNs536 K n (Fin s)),
      ev K _ (optionDef_136 p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (aux_sym_8158 p) J ≤ Finsupp.weight (aux_sym_8158 p) I ∧
        c J ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_8158 p)).F (Finsupp.weight (aux_sym_8158 p) J) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : aux_sym_3628 p (Option (Fin s)) (optionDef_140 K s n), e = aux_sym_3790 p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : aux_sym_3628 p (Fin s) (optionDef_140 K s n), z = aux_sym_3628.map C (aux_sym_3790 p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (optionDef_140 K s n), u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i :=
    ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (optionDef_140 K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : aux_sym_3628 p (Fin s) (optionDef_140 K s n), y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, aux_sym_2202⟩ : ∃ pt : aux_sym_3628 p (Option (Fin s)) (optionDef_140 K s n), pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (auxDef_1230 p K s n).F := aux_sym_6310.aux_mono_lem_153 _
  have he1 : ∀ o, aux_sym_6310.aux_sym_3264 (auxDef_1230 p K s n) (-1) (n - 1) (e o) := fun o => by
    rw [he]; exact option_lem_2 o _
  have h_step_18726 : ∀ j, aux_sym_6310.aux_sym_3264 (auxDef_1230 p K s n) 0 (n - 1) (z j) := fun j => by
    rw [hz]; exact witt_ring_hom_lem_13 _ _
  have h_step_52848 : aux_sym_6310.aux_sym_3264 (optionDef_85 p K s n) 0 (n - 1) (e none) := by
    rw [he]; exact option_lem_5 _
  have h_step_2215 : ∀ j, aux_sym_6310.aux_sym_3264 (optionDef_85 p K s n) 1 (n - 1) (e (some j)) := fun j => by
    rw [he]; exact option_lem_15 j _
  have hzJ : ∀ j, aux_sym_6310.aux_sym_3264 (optionDef_85 p K s n) 1 (n - 1) (z j) := fun j => by
    rw [hz]; exact witt_ring_hom_lem_18 j _
  have hu1 : aux_sym_6310.aux_sym_3264 (auxDef_1230 p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun i _ => aux_sym_6310.aux_sym_3264.mono m1 ((he1 none).aux_sym_191.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : aux_sym_6310.aux_sym_3264 (auxDef_1230 p K s n) 0 (n - 1) u := by
    have h := (aux_sym_6310.aux_sym_3264.aux_sym_62 (Φ := auxDef_1230 p K s n) (m := n - 1)).add (hu1.mono m1 (by norm_num))
    have h2 : (1 : WittVector p (optionDef_140 K s n)) + (u - 1) = u := by ring
    rwa [h2] at h
  have h_step_31377 : aux_sym_6310.aux_sym_3264 (optionDef_85 p K s n) 0 (n - 1) u := by
    rw [hu]
    exact aux_sym_6310.aux_sym_3264.aux_sym_39 fun i _ => (h_step_52848.aux_sym_191.pow i).aux_lem_439 (mul_zero _)
  have hxJ : aux_sym_6310.aux_sym_3264 (optionDef_85 p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (aux_sym_6310.aux_sym_3264.aux_sym_62 (Φ := optionDef_85 p K s n) (m := n - 1)).add h_step_52848
  have h_step_21851 : ∀ j, aux_sym_6310.aux_sym_3264 (auxDef_1230 p K s n) (-1) (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((h_step_18726 j).mul hu1).aux_lem_439 (by norm_num)).add (((he1 (some j)).mul hu0).aux_lem_439 (by norm_num))
  have h_step_53726 : ∀ j, aux_sym_6310.aux_sym_3264 (optionDef_85 p K s n) 1 (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (h_step_2215 j)).mul h_step_31377).aux_lem_439 (add_zero _)).add (hzJ j).aux_sym_191
  have h_step_54523 : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx]
    have h := geom_sum_mul_neg (-e none) (M + 1)
    rwa [sub_neg_eq_add] at h
  obtain ⟨d, hd⟩ : ∃ d : aux_sym_3628 p (Option (Fin s)) (optionDef_140 K s n), d = aux_sym_3628.map C (optionDef_136 p K s n) + e - pt :=
    ⟨_, rfl⟩
  have h_step_4738 : ∀ o, aux_sym_6310.aux_sym_3264 (auxDef_1230 p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    intro o
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, aux_sym_2202, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, aux_sym_3628.map, optionDef_136, map_one]
        ring
      rw [h0]
      exact aux_sym_6310.aux_sym_3264.aux_sym_256
    | some j =>
      have h_step_281 : aux_sym_3628.map C (optionDef_136 p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, aux_sym_2202, Pi.sub_apply, Pi.add_apply, Option.elim_some, h_step_281, hy]
        linear_combination (-(z j + e (some j))) * h_step_54523
      rw [h0]
      exact (((h_step_18726 j).add ((he1 (some j)).mono m1 (by norm_num))).mul ((he1 none).aux_sym_191.pow (M + 1))).aux_lem_439
        (by push_cast; ring)
  have h1 : ev K _ (optionDef_136 p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = aux_sym_3628.map C (optionDef_136 p K s n) + e := by rw [hd]; abel
    rw [hs, he, ring_hom_coeff_lem]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have hs : (aux_sym_1175 p _ K Qs).support ⊆ insert 0 (aux_sym_1175 p _ K Qs).support := Finset.subset_insert _ _
    have h_step_42554 : ev K _ d (monomial (0 : aux_sym_87 fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev, aeval_monomial]
    rw [aux_decl_174 pt d Qs hs, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), MvPolynomial.coeff_add, aux_lem_13119,
      Module.End.one_apply, h_step_42554, mul_one]
    have hmem : (∑ J ∈ (insert 0 (aux_sym_1175 p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈ (auxDef_1230 p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J aux_sym_5952 => ?_
      have hm := aux_mem_lem_2644 (auxDef_1230 p K s n) m1 alg_hom_mem_lem_55 h_step_4738 J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (aux_sym_8158 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := finsupp_le_lem_4 (p := p) (Finset.ne_of_mem_erase aux_sym_5952)
        nlinarith
      have h := (auxDef_1230 p K s n).mul (aux_mem_lem_2410 (ev K _ pt (D p K J Qs))) (m1 hle hm)
      rwa [zero_add] at h
    have h_step_18726 : (∑ J ∈ (insert 0 (aux_sym_1175 p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)).coeff I = 0 := by
      by_contra aux_sym_8036
      have := finsupp_le_of_option_lem_2 hmem (mem_support_iff.2 aux_sym_8036)
      push_cast at this hI
      omega
    rw [h_step_18726, add_zero]
  have h4 : ev K _ y Q = ∑ J ∈ (aux_sym_1175 p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    have hyz : y = z + (y - z) := by abel
    conv_lhs => rw [hyz]
    rw [aux_decl_174 z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, ring_hom_eq_lem_88, aux_eq_lem_5603]
  refine ⟨(aux_sym_1175 p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, aux_sym_2202, aux_sym_446, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have h_step_23792 : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (optionDef_85 p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (optionDef_85 p K s n).F 0 := by
        have := hxJ 0 (Nat.zero_le _)
        rwa [zero_mul] at this
      have := aux_sym_6310.aux_sym_6440.pow _ (aux_sym_6310.aux_sym_6440.pow _ h0 (p ^ (n - 1))) (n * k)
      rwa [mul_zero, mul_zero] at this
    have h_step_43513 := aux_mem_lem_2644 (optionDef_85 p K s n) aux_mono_lem_61 alg_hom_mem_lem_65 h_step_53726 J
    have h_step_36807 := aux_mem_lem_2644 (auxDef_1230 p K s n) m1 alg_hom_mem_lem_55 h_step_21851 J
    have h_step_2011 := (optionDef_85 p K s n).mul h_step_23792 h_step_43513
    have h_step_39321 := (auxDef_1230 p K s n).mul (aux_mem_lem_2410 ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) h_step_36807
    refine ⟨?_, ?_⟩
    · have := finsupp_le_of_option_lem_2 h_step_39321 (mem_support_iff.2 hc)
      linarith
    · have hc' := h_step_2011 I
      refine aux_sym_6310.aux_mono_lem_153 _ ?_ hc'
      have : 0 ≤ Finsupp.weight (fun v : aux_sym_384 (fun _ : Option (Fin s) => n) =>
          if v.1.1 = none then 0 else aux_sym_8158 p v) I := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_nonneg fun v _ => by
          split_ifs <;> simp only [aux_sym_8158, nsmul_eq_mul] <;> positivity
      linarith

end affine

end aux_sym_5167.V.AuxNs272.Affine

namespace aux_sym_5167.V.AuxNs272
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.AuxNs272.AuxNs5203 aux_sym_5167.V.AuxNs272.Affine
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)

theorem aux_lem_2122 : auxDef_13367 := by
  intro clear s n k hn
  obtain ⟨κ, hκ⟩ := mvpoly_prime_ne_zero_lem ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q h_step_17208 h_step_17065 => ?_⟩
  classical
  obtain ⟨Qs, h_step_24991, aux_sym_446⟩ := clear p K (Fin s) n k Q hn h_step_17065
  have h_step_50796 : ev K _ (optionDef_136 p K s n) Qs = Q := by
    have h1 := aux_sym_446 (AuxNs536 K n (Fin s)) 1 (aux_sym_3790 p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, aux_eq_lem_5603] at h1
    exact h1
  have h_step_33900 : Qs ≠ 0 := fun h => h_step_17208 (by rw [← h_step_50796, h, map_zero])
  obtain ⟨h, δ, aux_sym_8602, hhom, h_step_22942, h_step_26455⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) h_step_33900 h_step_24991 le_rfl
  have h_step_26873 := submodule_le_lem_8 h_step_24991 (mem_of_mvpoly_lem_114 (fun _ => hn) hhom) h_step_26455
  obtain ⟨G, hG⟩ : ∃ G : Set (AuxNs536 K n (Fin s)), G = {x | ∃ J : aux_sym_87 fun _ : Fin s => n,
      aux_sym_377 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDef_45 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : aux_sym_87 fun _ : Option (Fin s) => n, aux_sym_377 p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ submoduleDef_45 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (optionDef_136 p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    intro I hI A hA
    have hI' : aux_sym_377 p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := finsupp_le_lem_20 (p := p) hn hI'
    obtain ⟨t, c, aux_sym_4200, hc⟩ := finset_finsupp_ne_zero_of_witt_lem (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) aux_sym_446 I (by push_cast at hw ⊢; linarith)
    rw [map_mul, aux_sym_4200, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_step_15598 : c J = 0
    · rw [h_step_15598, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J h_step_15598
    have hA' : A ∈ submoduleDef_45 p _ K 1 (κ : ℝ) := aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hA a ha).trans (by exact_mod_cast h_step_22942)
    have h1 : c J ∈ submoduleDef_45 p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := aux_mem_lem_1207 hn hcF (hJI.trans hw)
    have h2 := aux_sym_3570 h1 (mem_of_option_lem_6 hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (le_of_finsupp_lem hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (optionDef_136 p K s n) A, aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (optionDef_136 p K s n) (aux_sym_2528 p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K G := by
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (optionDef_136 p K s n)).toLinearMap)).2 ?_ h_step_26873
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [option_of_mvpoly_lem hn] at hσ
  subst hG
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : aux_sym_87 fun _ : Fin s => n, aux_sym_377 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDef_45 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : AuxNs536 K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J aux_sym_5952 A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, aux_sym_8476 K s h, ne_zero_of_mvpoly_lem_4 hhom aux_sym_8602,
    (mvpoly_le_of_option_lem_10 hhom).trans (h_step_22942.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨aux_sym_5952 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end aux_sym_5167.V.AuxNs272
