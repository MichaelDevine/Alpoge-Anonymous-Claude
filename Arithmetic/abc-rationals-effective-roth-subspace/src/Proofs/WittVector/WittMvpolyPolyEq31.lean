import Proofs.WittVector.WittMvpolyRingHom38
import Proofs.WittVector.WittMvpolyLocalizationEq3

noncomputable section

namespace aux_sym_4781.AuxNs6637
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_8528 (auxDef_4972 wittMvpolyPrimeDef_3)

section weights
variable {p : ℕ} [Fact p.Prime]

private theorem finsupp_eq_lem_177 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, mul_left_comm]

theorem finsupp_le_lem_20 {ι : Type} {n : ℕ} (hn : 0 < n) {a : aux_sym_87 fun _ : ι => n}
    {c : ℕ} (h : aux_sym_377 p 1 a ≤ c) : Finsupp.weight (aux_sym_8158 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  exact_mod_cast (aux_iff_lem_100 hn a c).1 h

theorem le_of_finsupp_lem {ι : Type} {n : ℕ} (hn : 0 < n) {a : aux_sym_87 fun _ : ι => n}
    {c : ℕ} (h : Finsupp.weight (aux_sym_8158 p) a ≤ c * (p : ℤ) ^ (n - 1)) : aux_sym_377 p 1 a ≤ c :=
  (aux_iff_lem_100 hn a c).2 (by exact_mod_cast h)

end weights

section affine
variable {p : ℕ} {K : Type} [Field K] {s n : ℕ}

variable (K s n) in
private abbrev optionDef_87 : Type := AuxStruct4 (auxDef_4972 K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
private abbrev auxDef_9480 : aux_sym_6310.aux_sym_6440 (optionDef_87 K s n) :=
  aux_sym_6310.mvpolyFinsetFinsuppDef_3 _ fun v => -aux_sym_8158 p v

variable (p s n) in
private def auxDef_8994 (v : aux_sym_384 fun _ : Option (Fin s) => n) : ℤ :=
  if v.1.1 = none then 0 else aux_sym_8158 p v

variable (p K s n) in
private abbrev finsuppDef_47 : aux_sym_6310.aux_sym_6440 (optionDef_87 K s n) :=
  auxDef_10656 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_8158 p)) (-Finsupp.weight (auxDef_8994 p s n))

variable (K s) in
def aux_sym_3584 : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K :=
  aeval fun o => o.elim 1 X

private theorem finsupp_le_of_option_lem {f : optionDef_87 K s n} {x : ℤ}
    (hf : f ∈ (auxDef_9480 p K s n).F x) {a : aux_sym_87 fun _ : Option (Fin s) => n}
    (ha : a ∈ f.support) : -x ≤ Finsupp.weight (aux_sym_8158 p) a := by
  have h := aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.1 hf a ha
  have := finsupp_eq_lem_177 (-1) (aux_sym_8158 p) a
  simp only [neg_one_mul] at this
  rw [this] at h
  linarith

private theorem alg_hom_mem_lem_39 (c : K) :
    algebraMap K (optionDef_87 K s n) c ∈ (auxDef_9480 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact aux_sym_6310.aux_mem_lem_2219 _ _

private theorem alg_hom_mem_lem_14 (c : K) :
    algebraMap K (optionDef_87 K s n) c ∈ (finsuppDef_47 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact aux_mem_lem_2498 _ (aux_sym_6310.aux_mem_lem_2219 _ _)

private theorem finsupp_le_of_option_lem_3 (a : aux_sym_87 fun _ : Option (Fin s) => n) :
    0 ≤ Finsupp.weight (auxDef_8994 p s n) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  unfold auxDef_8994 aux_sym_8158
  split_ifs <;> positivity

variable [Fact p.Prime]

variable (p K s n) in
def optionDef_35 : aux_sym_3628 p (Option (Fin s)) (auxDef_4972 K n (Fin s)) :=
    fun o => o.elim 1 (aux_sym_3790 p _ K)

omit [Fact p.Prime] in
private theorem aux_mem_lem_926 (f : optionDef_87 K s n) :
    f ∈ (auxDef_9480 p K s n).F 0 := by
  refine aux_sym_6310.finsupp_iff_of_mvpoly_lem_3.2 fun a _ => ?_
  have := finsupp_eq_lem_177 (-1) (aux_sym_8158 p) a
  simp only [neg_one_mul] at this
  rw [this]
  linarith [finsupp_le_lem_15 (p := p) a]

omit [Fact p.Prime] in
private theorem of_option_lem_33 (o : Option (Fin s)) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (auxDef_9480 p K s n) (-1) m (aux_sym_3790 p _ (auxDef_4972 K n (Fin s)) o) :=
  aux_lem_25494 _ o m fun v _ => by
    rw [neg_one_mul]
    exact aux_sym_6310.aux_mem_lem_2527 _ v

omit [Fact p.Prime] in
private theorem aux_lem_19240 (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (finsuppDef_47 p K s n) 0 m (aux_sym_3790 p _ (auxDef_4972 K n (Fin s)) none) :=
  aux_lem_25494 _ none m fun v aux_sym_6589 => aux_mem_lem_874 v (by simp [Finsupp.weight_single, auxDef_8994, aux_sym_6589])

omit [Fact p.Prime] in
private theorem aux_lem_19708 (l : Fin s) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (finsuppDef_47 p K s n) 1 m (aux_sym_3790 p _ (auxDef_4972 K n (Fin s)) (some l)) :=
  aux_lem_25494 _ (some l) m fun v aux_sym_6589 => aux_mem_lem_874 v
    (by simp [Finsupp.weight_single, auxDef_8994, aux_sym_6589, aux_sym_8158])

private theorem witt_ring_hom_lem_2 (w : WittVector p (auxDef_4972 K n (Fin s))) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (auxDef_9480 p K s n) 0 m
      (WittVector.map (C : auxDef_4972 K n (Fin s) →+* optionDef_87 K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact aux_sym_6310.aux_mem_lem_2219 _ _

private theorem witt_ring_hom_lem (l : Fin s) (m : ℕ) :
    aux_sym_6310.aux_sym_3264 (finsuppDef_47 p K s n) 1 m
      (WittVector.map (C : auxDef_4972 K n (Fin s) →+* optionDef_87 K s n) (aux_sym_3790 p _ K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine aux_mem_lem_2498 _ ?_
  by_cases hj : j < n
  · have hc : (aux_sym_3790 p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aux_sym_3790, hj]
    rw [hc]
    exact aux_sym_6310.aux_mem_lem_2527 (aux_sym_8158 p) _
  · have hc : (aux_sym_3790 p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [aux_sym_3790, hj]
    rw [hc]
    exact zero_mem _

theorem mem_of_option_lem_4 (hn : 0 < n) {A : auxDef_4972 K n (Option (Fin s))} {c : ℕ}
    (hA : A ∈ submoduleDef_45 p _ K 1 c) : ev K _ (optionDef_35 p K s n) A ∈ submoduleDef_45 p _ K 1 c := by
  refine aux_mem_lem_1207 hn ?_ le_rfl
  unfold ev
  refine aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem _ (aux_sym_6310.aux_mono_lem_153 _) (fun a => ?_) (aux_sym_8158 p) _ _ A (fun v _ => ?_)
    fun a ha => finsupp_le_lem_20 hn (aux_sym_6919.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact aux_sym_6310.aux_mem_lem_2219 _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      change (1 : WittVector p (auxDef_4972 K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact aux_sym_6310.aux_mono_lem_153 _ (by simp [aux_sym_8158]) (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_8158 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      change (aux_sym_3790 p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (aux_sym_3790 p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aux_sym_3790, hj]
      rw [hc]
      exact aux_sym_6310.aux_mem_lem_2527 (aux_sym_8158 p) _

theorem option_of_mvpoly_lem_5 (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (optionDef_35 p K s n) (aux_sym_2528 p (fun _ : Option (Fin s) => n) K f) =
      aux_sym_2528 p (fun _ : Fin s => n) K (aux_sym_3584 K s f) := by
  have h : (ev K _ (optionDef_35 p K s n)).comp (aux_sym_2528 p (fun _ : Option (Fin s) => n) K) =
      (aux_sym_2528 p (fun _ : Fin s => n) K).comp (aux_sym_3584 K s) := by
    refine algHom_ext fun o => ?_
    have aux_sym_6589 : (aux_sym_3790 p (fun _ : Option (Fin s) => n) K o).coeff 0 =
        X (aux_sym_9444.aux_decl_417 (fun _ => hn) o) :=
      aux_sym_9444.coeff_lem_88 (p := p) (A := K) (aux_sym_9444.aux_decl_417 (fun _ => hn) o)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aux_sym_2528, aeval_X, map_pow, aux_sym_6589, aux_lem_23598]
    cases o <;> simp [aux_sym_9444.aux_decl_417, optionDef_35, aux_sym_3584, aux_sym_2528]
  exact DFunLike.congr_fun h f

private theorem mvpoly_poly_of_option_lem_3 (f : MvPolynomial (Option (Fin s)) K) :
    aux_sym_3584 K s f =
      Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : aux_sym_3584 K s =
      ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars
        K).comp (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [aux_sym_3584, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

private theorem coeff_lem_29 (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (aux_sym_3584 K s f).coeff m =
      ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [mvpoly_poly_of_option_lem_3, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

private theorem finsupp_eq_lem_101 (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fintype.sum_option, Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem ne_zero_of_mvpoly_option_lem_4 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) : aux_sym_3584 K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (aux_sym_3584 K s f).coeff a.some = 0 := by simp [hz]
  rw [coeff_lem_29, Finset.sum_eq_single (a none)] at hc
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
    rw [← h3, Polynomial.notMem_support_iff.1 hnot]
    simp

theorem mvpoly_le_of_option_lem_6 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : (aux_sym_3584 K s f).totalDegree ≤ δ := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (coeff_lem_29 f m ▸ mem_support_iff.1 hm)
  have h1 := hf hi
  rw [finsupp_eq_lem_101] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem finset_finsupp_ne_zero_of_witt_lem {k : ℕ} {Q : auxDef_4972 K n (Fin s)}
    {Qs : auxDef_4972 K n (Option (Fin s))}
    (aux_sym_446 : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : aux_sym_3628 p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs =
        (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : aux_sym_87 fun _ : Option (Fin s) => n) :
    ∃ (t : Finset (aux_sym_87 fun _ : Fin s => n))
      (c : (aux_sym_87 fun _ : Fin s => n) → auxDef_4972 K n (Fin s)),
      ev K _ (optionDef_35 p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (aux_sym_8158 p) J ≤ Finsupp.weight (aux_sym_8158 p) I ∧
        c J ∈ (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K (aux_sym_8158 p)).F (Finsupp.weight (aux_sym_8158 p) J) := by
  classical
  obtain ⟨M, hI⟩ : ∃ M : ℕ, Finsupp.weight (aux_sym_8158 p) I < M + 1 :=
    ⟨(Finsupp.weight (aux_sym_8158 p) I).toNat, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : aux_sym_3628 p (Option (Fin s)) (optionDef_87 K s n), e = aux_sym_3790 p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : aux_sym_3628 p (Fin s) (optionDef_87 K s n), z = aux_sym_3628.map C (aux_sym_3790 p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (optionDef_87 K s n),
      u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (optionDef_87 K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : aux_sym_3628 p (Fin s) (optionDef_87 K s n),
      y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, aux_sym_2202⟩ : ∃ pt : aux_sym_3628 p (Option (Fin s)) (optionDef_87 K s n),
      pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (auxDef_9480 p K s n).F := aux_sym_6310.aux_mono_lem_153 _
  have he1 (o) : aux_sym_6310.aux_sym_3264 (auxDef_9480 p K s n) (-1) (n - 1) (e o) := he ▸ of_option_lem_33 o _
  have h_step_18726 (j) : aux_sym_6310.aux_sym_3264 (auxDef_9480 p K s n) 0 (n - 1) (z j) := hz ▸ witt_ring_hom_lem_2 _ _
  have h_step_52848 : aux_sym_6310.aux_sym_3264 (finsuppDef_47 p K s n) 0 (n - 1) (e none) := he ▸ aux_lem_19240 _
  have h_step_2215 (j) : aux_sym_6310.aux_sym_3264 (finsuppDef_47 p K s n) 1 (n - 1) (e (some j)) :=
    he ▸ aux_lem_19708 j _
  have hzJ (j) : aux_sym_6310.aux_sym_3264 (finsuppDef_47 p K s n) 1 (n - 1) (z j) := hz ▸ witt_ring_hom_lem j _
  have hu1 : aux_sym_6310.aux_sym_3264 (auxDef_9480 p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun i _ => aux_sym_6310.aux_sym_3264.mono m1 ((he1 none).aux_sym_191.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : aux_sym_6310.aux_sym_3264 (auxDef_9480 p K s n) 0 (n - 1) u := by
    have h := (aux_sym_6310.aux_sym_3264.aux_sym_62 (Φ := auxDef_9480 p K s n) (m := n - 1)).add
      (hu1.mono m1 (by norm_num))
    rwa [add_sub_cancel] at h
  have h_step_31377 : aux_sym_6310.aux_sym_3264 (finsuppDef_47 p K s n) 0 (n - 1) u := by
    rw [hu]
    exact aux_sym_6310.aux_sym_3264.aux_sym_39 fun i _ => (h_step_52848.aux_sym_191.pow i).aux_lem_439 (mul_zero _)
  have hxJ : aux_sym_6310.aux_sym_3264 (finsuppDef_47 p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (aux_sym_6310.aux_sym_3264.aux_sym_62 (Φ := finsuppDef_47 p K s n) (m := n - 1)).add h_step_52848
  have h_step_21851 (j) : aux_sym_6310.aux_sym_3264 (auxDef_9480 p K s n) (-1) (n - 1) ((y - z) j) := by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((h_step_18726 j).mul hu1).aux_lem_439 (by norm_num)).add
      (((he1 (some j)).mul hu0).aux_lem_439 (by norm_num))
  have h_step_53726 (j) : aux_sym_6310.aux_sym_3264 (finsuppDef_47 p K s n) 1 (n - 1) ((y - z) j) := by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (h_step_2215 j)).mul h_step_31377).aux_lem_439 (add_zero _)).add (hzJ j).aux_sym_191
  have h_step_54523 : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx, ← sub_neg_eq_add 1 (e none)]
    exact geom_sum_mul_neg (-e none) (M + 1)
  obtain ⟨d, hd⟩ : ∃ d : aux_sym_3628 p (Option (Fin s)) (optionDef_87 K s n),
      d = aux_sym_3628.map C (optionDef_35 p K s n) + e - pt := ⟨_, rfl⟩
  have h_step_4738 (o) : aux_sym_6310.aux_sym_3264 (auxDef_9480 p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, aux_sym_2202, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, aux_sym_3628.map,
          optionDef_35, map_one]
        ring
      rw [h0]
      exact aux_sym_6310.aux_sym_3264.aux_sym_256
    | some j =>
      have h_step_281 : aux_sym_3628.map C (optionDef_35 p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, aux_sym_2202, Pi.sub_apply, Pi.add_apply, Option.elim_some, h_step_281, hy]
        linear_combination (-(z j + e (some j))) * h_step_54523
      rw [h0]
      exact (((h_step_18726 j).add ((he1 (some j)).mono m1 (by norm_num))).mul
        ((he1 none).aux_sym_191.pow (M + 1))).aux_lem_439 (by push_cast; ring)
  have h1 : ev K _ (optionDef_35 p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = aux_sym_3628.map C (optionDef_35 p K s n) + e := by rw [hd]; abel
    rw [hs, he, ring_hom_coeff_lem]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have h_step_42554 : ev K _ d (monomial (0 : aux_sym_87 fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev]
    rw [aux_decl_174 pt d Qs (Finset.subset_insert 0 _),
      ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), aux_lem_13119,
      Module.End.one_apply, h_step_42554, mul_one]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_eq_left]
    have hmem : (∑ J ∈ (insert 0 (aux_sym_1175 p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈
          (auxDef_9480 p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J aux_sym_5952 => ?_
      have hm := aux_mem_lem_2644 _ m1 alg_hom_mem_lem_39 h_step_4738 J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (aux_sym_8158 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := finsupp_le_lem_4 (p := p) (Finset.ne_of_mem_erase aux_sym_5952)
        nlinarith
      simpa using (auxDef_9480 p K s n).mul
        (aux_mem_lem_926 (ev K _ pt (D p K J Qs))) (m1 hle hm)
    by_contra aux_sym_8036
    have := finsupp_le_of_option_lem hmem (mem_support_iff.2 aux_sym_8036)
    push_cast at this hI
    omega
  have h4 : ev K _ y Q =
      ∑ J ∈ (aux_sym_1175 p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    conv_lhs => rw [← add_sub_cancel z y]
    rw [aux_decl_174 z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, ring_hom_eq_lem_88, aux_eq_lem_5603]
  refine ⟨(aux_sym_1175 p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, aux_sym_2202, aux_sym_446, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have h_step_23792 : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (finsuppDef_47 p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (finsuppDef_47 p K s n).F 0 := by simpa using hxJ 0 (Nat.zero_le _)
      simpa using aux_sym_6310.aux_sym_6440.pow _ (aux_sym_6310.aux_sym_6440.pow _ h0 (p ^ (n - 1))) (n * k)
    have h_step_43513 := aux_mem_lem_2644 _ (aux_mono_lem_61 (aux_sym_6310.aux_mono_lem_153 _) _)
      alg_hom_mem_lem_14 h_step_53726 J
    have h_step_36807 := aux_mem_lem_2644 _ m1 alg_hom_mem_lem_39 h_step_21851 J
    have h_step_2011 := (finsuppDef_47 p K s n).mul h_step_23792 h_step_43513
    have h_step_39321 := (auxDef_9480 p K s n).mul
      (aux_mem_lem_926 ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) h_step_36807
    refine ⟨by linarith [finsupp_le_of_option_lem h_step_39321 (mem_support_iff.2 hc)], ?_⟩
    refine aux_sym_6310.aux_mono_lem_153 _ ?_ (aux_sym_665.1 h_step_2011 I)
    have := finsupp_le_of_option_lem_3 (p := p) I
    simp only [AddMonoidHom.neg_apply]
    linarith

end affine

theorem mvpoly_ne_zero_lem_4 (aux_sym_6476 : wittMvpolyPrimeDef_3) (s n k : ℕ) (hn : 0 < n) :
    ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : auxDef_4972 K n (Fin s)), Q ≠ 0 →
        Q ∈ submoduleDef_45 p _ K 1 k →
        ∃ (m : ℕ) (J : Fin m → aux_sym_87 fun _ : Fin s => n) (A : Fin m → auxDef_4972 K n (Fin s))
          (h : MvPolynomial (Fin s) K), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          aux_sym_2528 p _ K h = ∑ i, A i * D p K (J i) Q ∧
          ∀ i, aux_sym_377 p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ submoduleDef_45 p _ K 1 e := by
  obtain ⟨κ, hκ⟩ := mvpoly_prime_ne_zero_lem ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q h_step_17208 h_step_17065 => ?_⟩
  classical
  obtain ⟨Qs, h_step_24991, aux_sym_446⟩ := aux_decl_485 aux_sym_6476 p K (Fin s) n k Q hn h_step_17065
  have h_step_50796 : ev K _ (optionDef_35 p K s n) Qs = Q := by
    have h := aux_sym_446 (auxDef_4972 K n (Fin s)) 1 (aux_sym_3790 p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, aux_eq_lem_5603] at h
    exact h
  have h_step_33900 : Qs ≠ 0 := fun h => h_step_17208 (by rw [← h_step_50796, h, map_zero])
  obtain ⟨h, δ, aux_sym_8602, hhom, h_step_22942, h_step_26455⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K
    (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) h_step_33900 h_step_24991 le_rfl
  have h_step_26873 := submodule_le_lem_8 h_step_24991 (mem_of_mvpoly_lem_114 (fun _ => hn) hhom) h_step_26455
  set G : Set (auxDef_4972 K n (Fin s)) := {x | ∃ J : aux_sym_87 fun _ : Fin s => n,
      aux_sym_377 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDef_45 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q}
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)
  have key (I : aux_sym_87 fun _ : Option (Fin s) => n)
      (hI : aux_sym_377 p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ)) (A)
      (hA : A ∈ submoduleDef_45 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ)) :
      ev K _ (optionDef_35 p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    have hw := finsupp_le_lem_20 (p := p) (c := 2 * ((s + 1) * (n - 1))) hn (by exact_mod_cast hI)
    obtain ⟨t, c, aux_sym_4200, hc⟩ := finset_finsupp_ne_zero_of_witt_lem (k := k) aux_sym_446 I
    rw [map_mul, aux_sym_4200, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases h_step_15598 : c J = 0
    · simp [h_step_15598]
    obtain ⟨hJI, hcF⟩ := hc J h_step_15598
    have hA' : A ∈ submoduleDef_45 p _ K 1 (κ : ℝ) :=
      aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hA a ha).trans (by exact_mod_cast h_step_22942)
    have h2 := aux_sym_3570 (aux_mem_lem_1207 hn hcF (hJI.trans hw)) (mem_of_option_lem_4 hn hA')
    refine Submodule.subset_span ⟨J, (le_of_finsupp_lem hn (hJI.trans hw)).trans
      (by exact_mod_cast hc0), c J * ev K _ (optionDef_35 p K s n) A,
      aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : aux_sym_2528 p (fun _ : Fin s => n) K (aux_sym_3584 K s h) ∈ Submodule.span K G := by
    rw [← option_of_mvpoly_lem_5 hn]
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (optionDef_35 p K s n)).toLinearMap)).2 ?_ h_step_26873
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  choose J aux_sym_5952 A hA hgA using fun i => (g i).2
  refine ⟨m, J, fun i => f i • A i, aux_sym_3584 K s h, ne_zero_of_mvpoly_option_lem_4 hhom aux_sym_8602,
    (mvpoly_le_of_option_lem_6 hhom).trans (h_step_22942.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨aux_sym_5952 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  exact Finset.sum_congr rfl fun i _ => by rw [hgA i, smul_mul_assoc]

end aux_sym_4781.AuxNs6637
