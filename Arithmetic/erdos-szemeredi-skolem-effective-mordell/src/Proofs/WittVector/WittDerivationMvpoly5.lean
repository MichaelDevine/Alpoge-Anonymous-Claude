module
public import Proofs.MvPolynomial.MvpolyMatrixDetDefs2
public import Proofs.WittVector.WittMvpolyFinrankLt
public import Proofs.WittVector.WittMvpolySubmodule34

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs2225

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

section AuxNs1114

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]

def aux_decl_236 (l : ι) : aux_sym_384 (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def auxDef_6998 (l : ι) : aux_sym_384 (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def mvpolyRingHomEvalDef_16 : MvPolynomial ι ℤ →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2) :=
  eval₂Hom (Int.castRingHom _) fun l => X (aux_decl_236 l)

def derivationMvpolyDef_8 (l : ι) :
    Derivation (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2))
      (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) :=
  pderiv (aux_decl_236 l) - (X (aux_decl_236 l) ^ (p - 1) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) •
    pderiv (auxDef_6998 l)

theorem coeff_lem_77 (V : AuxNs426 ι) (i : V.dependent) :
    (V.aux_decl_31 p i).coeff 0 = mvpolyRingHomEvalDef_16 p (V.eqn i) := by
  have h : (WittVector.constantCoeff (p := p)
      (R := AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2))).comp
      (aeval (aux_sym_3790 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p))).toRingHom = mvpolyRingHomEvalDef_16 p := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [mvpolyRingHomEvalDef_16, aux_decl_236, aux_sym_3790]
  exact DFunLike.congr_fun h (V.eqn i)

omit [DecidableEq ι] in
theorem aux_iff_lem_258 {l m : ι} : aux_decl_236 m = aux_decl_236 l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : aux_sym_384 (fun _ : ι => 2) => v.1.1) h
    simpa [aux_decl_236] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem aux_iff_lem_200 {l m : ι} : auxDef_6998 m = auxDef_6998 l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : aux_sym_384 (fun _ : ι => 2) => v.1.1) h
    simpa [auxDef_6998] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem aux_ne_lem_117 (l m : ι) : auxDef_6998 m ≠ aux_decl_236 l := by
  intro h
  have := congrArg (fun v : aux_sym_384 (fun _ : ι => 2) => v.1.2) h
  simp [aux_decl_236, auxDef_6998] at this

def derivationMvpolyDef_6 (l : ι) :
    Derivation ℤ (AuxStruct4 ℤ (fun _ : ι => 2)) (AuxStruct4 ℤ (fun _ : ι => 2)) :=
  pderiv (aux_decl_236 l) - (X (aux_decl_236 l) ^ (p - 1) : AuxStruct4 ℤ (fun _ : ι => 2)) • pderiv (auxDef_6998 l)

omit [DecidableEq ι] in
theorem witt_mvpoly_lem_6 (l : ι) :
    aux_sym_3790 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) l =
      WittVector.map (MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)))
        (aux_sym_3790 p (fun _ : ι => 2) ℤ l) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  unfold aux_sym_3790
  rw [WittVector.coeff_mk, WittVector.coeff_mk]
  split_ifs
  · exact (map_X _ _).symm
  · exact (map_zero _).symm

theorem aeval_eq_of_mvpoly_ring_hom_lem_9 {σ R S : Type} [CommRing R] [CommRing S] (k : R →+* S)
    (x : σ → R) (f : MvPolynomial σ ℤ) : k (aeval x f) = aeval (fun s => k (x s)) f := by
  have := MvPolynomial.comp_aeval (R := ℤ) x k.toIntAlgHom
  exact DFunLike.congr_fun this f

theorem witt_mvpoly_eq_lem_3 (V : AuxNs426 ι) (i : V.dependent) :
    V.aux_decl_31 p i = WittVector.map (MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)))
      (aeval (aux_sym_3790 p (fun _ : ι => 2) ℤ) (V.eqn i)) := by
  unfold AuxNs426.aux_decl_31
  rw [aeval_eq_of_mvpoly_ring_hom_lem_9]
  exact congrArg (fun x => aeval x (V.eqn i)) (funext (witt_mvpoly_lem_6 p))

theorem witt_coeff_eq_lem_6 {R : Type} [CommRing R] (w : WittVector p R) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : R) * w.coeff 1 := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_one]
  simp
  ring

omit [DecidableEq ι] [Fact p.Prime] in
theorem aux_eq_zero_lem_2030 (l m : ι) :
    derivationMvpolyDef_6 p l (X (aux_decl_236 m) ^ p + (p : AuxStruct4 ℤ (fun _ : ι => 2)) * X (auxDef_6998 m)) = 0 := by
  classical
  by_cases h : m = l
  · subst h
    simp [derivationMvpolyDef_6, Derivation.leibniz_pow, pderiv_X, aux_ne_lem_117]
    ring
  · simp [derivationMvpolyDef_6, Derivation.leibniz_pow, pderiv_X, Pi.single_apply, aux_iff_lem_258, h,
      aux_ne_lem_117]
    intro hmn
    exact absurd (aux_iff_lem_200.1 hmn) h

omit [DecidableEq ι] [Fact p.Prime] in
theorem aeval_eq_zero_of_mvpoly_lem_46 (l : ι) (f : MvPolynomial ι ℤ) :
    derivationMvpolyDef_6 p l (aeval (fun m => X (aux_decl_236 m) ^ p +
      (p : AuxStruct4 ℤ (fun _ : ι => 2)) * X (auxDef_6998 m)) f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f m hf =>
    rw [map_mul, Derivation.leibniz, hf, aeval_X, aux_eq_zero_lem_2030]
    simp

omit [DecidableEq ι] in
theorem coeff_aeval_of_mvpoly_lem_3 (l : ι) (f : MvPolynomial ι ℤ) :
    derivationMvpolyDef_6 p l ((aeval (aux_sym_3790 p (fun _ : ι => 2) ℤ) f).coeff 1) =
      -((aeval (aux_sym_3790 p (fun _ : ι => 2) ℤ) f).coeff 0 ^ (p - 1) *
        derivationMvpolyDef_6 p l ((aeval (aux_sym_3790 p (fun _ : ι => 2) ℤ) f).coeff 0)) := by
  set w := aeval (aux_sym_3790 p (fun _ : ι => 2) ℤ) f
  have hg : WittVector.ghostComponent 1 w = aeval (fun m => X (aux_decl_236 m) ^ p +
      (p : AuxStruct4 ℤ (fun _ : ι => 2)) * X (auxDef_6998 m)) f := by
    rw [aeval_eq_of_mvpoly_ring_hom_lem_9]
    refine congrArg (fun x => aeval x f) (funext fun m => ?_)
    rw [witt_coeff_eq_lem_6]
    unfold aux_sym_3790
    rw [WittVector.coeff_mk]
    simp [aux_decl_236, auxDef_6998]
  rw [witt_coeff_eq_lem_6] at hg
  have h0 := congrArg (derivationMvpolyDef_6 p l) hg
  rw [aeval_eq_zero_of_mvpoly_lem_46, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    Derivation.map_natCast] at h0
  have hp : (p : AuxStruct4 ℤ (fun _ : ι => 2)) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 : (p : AuxStruct4 ℤ (fun _ : ι => 2)) * (w.coeff 0 ^ (p - 1) * derivationMvpolyDef_6 p l (w.coeff 0) +
      derivationMvpolyDef_6 p l (w.coeff 1)) = 0 := by
    rw [← h0]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 := (mul_eq_zero.1 h1).resolve_left hp
  linear_combination h2

omit [DecidableEq ι] in
theorem mvpoly_lem_269 (l : ι) (c : AuxStruct4 ℤ (fun _ : ι => 2)) :
    derivationMvpolyDef_8 p l (MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) c) =
      MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) (derivationMvpolyDef_6 p l c) := by
  simp [derivationMvpolyDef_8, derivationMvpolyDef_6, pderiv_map]

theorem coeff_lem_9 (V : AuxNs426 ι) (i : V.dependent) (l : ι) :
    derivationMvpolyDef_8 p l ((V.aux_decl_31 p i).coeff 1) =
      -((V.aux_decl_31 p i).coeff 0 ^ (p - 1) * derivationMvpolyDef_8 p l ((V.aux_decl_31 p i).coeff 0)) := by
  rw [witt_mvpoly_eq_lem_3, WittVector.map_coeff, WittVector.map_coeff, mvpoly_lem_269, mvpoly_lem_269,
    coeff_aeval_of_mvpoly_lem_3]
  simp

omit [DecidableEq ι] in
theorem aux_injective_lem_325 : Function.Injective (aux_decl_236 (ι := ι)) := by
  intro a b h
  simpa [aux_decl_236] using congrArg (fun v : aux_sym_384 (fun _ : ι => 2) => v.1.1) h

omit [DecidableEq ι] in
theorem eq_of_mvpoly_lem_204 (f : MvPolynomial ι ℤ) :
    mvpolyRingHomEvalDef_16 p f = rename aux_decl_236 (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) f) := by
  have h : (mvpolyRingHomEvalDef_16 p : MvPolynomial ι ℤ →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) =
      (rename aux_decl_236 : MvPolynomial ι (aux_sym_1256.aux_sym_7932 p) →ₐ[aux_sym_1256.aux_sym_7932 p]
        AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)).toRingHom.comp
                (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvpolyRingHomEvalDef_16]
    · intro i
      simp [mvpolyRingHomEvalDef_16]
  exact RingHom.congr_fun h f

omit [DecidableEq ι] in
theorem mvpoly_eq_lem_232 (l : ι) (f : MvPolynomial ι ℤ) :
    derivationMvpolyDef_8 p l (mvpolyRingHomEvalDef_16 p f) = mvpolyRingHomEvalDef_16 p (pderiv l f) := by
  classical
  rw [eq_of_mvpoly_lem_204, eq_of_mvpoly_lem_204]
  simp only [derivationMvpolyDef_8, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  rw [pderiv_rename aux_injective_lem_325, pderiv_map]
  have h : pderiv (auxDef_6998 l)
      (rename aux_decl_236 (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) f)) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro aux_sym_6589
    obtain ⟨m, _, hm⟩ := Finset.mem_image.1 (vars_rename _ _ aux_sym_6589)
    have := congrArg (fun v : aux_sym_384 (fun _ : ι => 2) => v.1.2) hm
    simp [aux_decl_236, auxDef_6998] at this
  rw [h, mul_zero, sub_zero]

theorem aux_eq_lem_6560 (V : AuxNs426 ι) : V.primeDef_119 p = mvpolyRingHomEvalDef_16 p V.Δ ^ p := by
  have h : (aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p)).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p))) =
      (frobenius (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) p).comp (mvpolyRingHomEvalDef_16 p) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [mvpolyRingHomEvalDef_16, aux_decl_236, aux_sym_2528, aux_sym_3790, frobenius_def]
  exact DFunLike.congr_fun h V.Δ

omit [DecidableEq ι] in
theorem aux_lem_25201 (u : ι) :
    aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) = X (aux_decl_236 u) ^ p := by
  simp [aux_sym_2528, aux_sym_3790, aux_decl_236]

omit [DecidableEq ι] in
theorem eval_of_mvpoly_lem_17 (z : ι → ℤ) (f : MvPolynomial ι ℤ) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) (mvpolyRingHomEvalDef_16 p f) =
      (eval z f : aux_sym_1256.aux_sym_7932 p) := by
  have h : (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z)).toRingHom.comp
      (mvpolyRingHomEvalDef_16 p) = (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)).comp (MvPolynomial.eval z) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp only [RingHom.coe_comp, Function.comp_apply, mvpolyRingHomEvalDef_16, coe_eval₂Hom, eval₂_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, aeval_X, eval_X, eq_intCast]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)) (z l)
  exact DFunLike.congr_fun h f

omit [DecidableEq ι] in
theorem aux_eq_lem_15216 (l : ι) : aux_sym_3308 p (aux_decl_236 l) = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, aux_decl_236]
  field_simp
  ring

omit [DecidableEq ι] in
theorem aux_eq_lem_6158 (l : ι) : aux_sym_3308 p (auxDef_6998 l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [aux_sym_3308, auxDef_6998]
  field_simp

omit [DecidableEq ι] in
theorem mvpoly_mem_lem_13 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1)
    (f : MvPolynomial ι ℤ) :
    mvpolyRingHomEvalDef_16 p f ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω (f.totalDegree / p) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [eq_of_mvpoly_lem_204, aux_sym_6919]
  intro a ha
  rw [support_rename_of_injective aux_injective_lem_325] at ha
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
  have h_step_25190 := le_totalDegree (support_map_subset _ _ hm)
  rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  calc (m.sum fun l c => c • (ω (aux_decl_236 l).1.1 * aux_sym_3308 p (aux_decl_236 l)))
      ≤ m.sum fun _ c => (c : ℝ) / p := by
        unfold Finsupp.sum
        refine Finset.sum_le_sum fun l _ => ?_
        dsimp only
        rw [aux_eq_lem_15216, nsmul_eq_mul]
        have h1 : ω (aux_decl_236 l).1.1 * (1 / (p : ℝ)) ≤ 1 / p :=
          mul_le_of_le_one_left (by positivity) (hω l).2
        calc (m l : ℝ) * (ω (aux_decl_236 l).1.1 * (1 / p)) ≤ (m l : ℝ) * (1 / p) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (m l : ℝ) / p := by ring
    _ = ((m.sum fun _ c => c : ℕ) : ℝ) / p := by
        unfold Finsupp.sum
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ f.totalDegree / p := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast h_step_25190) hp.le

omit [DecidableEq ι] in
theorem aux_sym_3449 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ')
    {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)}
    (hF : F ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω γ) :
    F ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hF a ha).trans h

omit [DecidableEq ι] in
theorem aux_mem_lem_2521 {ω : ι → ℝ} {γ : ℝ} (s : aux_sym_87 (fun _ : ι => 2))
    (c : aux_sym_1256.aux_sym_7932 p) (h : aux_sym_377 p ω s ≤ γ) :
    monomial s c ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω γ := by
  classical
  refine aux_sym_6919.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact h

omit [DecidableEq ι] in
theorem aux_mem_lem_2330 {ω : ι → ℝ} (v : aux_sym_384 (fun _ : ι => 2)) :
    (X v : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) ∈
      submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω (ω v.1.1 * aux_sym_3308 p v) :=
  aux_mem_lem_2521 p _ _ (by simp [aux_sym_377, Finsupp.weight_single])

omit [DecidableEq ι] in
theorem mvpoly_mem_lem_30 {ω : ι → ℝ} (v : aux_sym_384 (fun _ : ι => 2))
    {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω d) :
    pderiv v F ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω (d - ω v.1.1 * aux_sym_3308 p v) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [pderiv_monomial]
  by_cases aux_sym_4750 : s v = 0
  · simp [aux_sym_4750]
  · apply aux_mem_lem_2521
    have h1 : Finsupp.single v 1 ≤ s := by
      simpa [Finsupp.single_le_iff] using Nat.one_le_iff_ne_zero.2 aux_sym_4750
    have h2 := aux_lem_25787 (p := p) ω (s - Finsupp.single v 1) (Finsupp.single v 1)
    rw [tsub_add_cancel_of_le h1] at h2
    have h3 : aux_sym_377 p ω (Finsupp.single v 1) = ω v.1.1 * aux_sym_3308 p v := by
      simp [aux_sym_377, Finsupp.weight_single]
    have h4 := aux_sym_6919.1 hF s hs
    linarith

omit [DecidableEq ι] in
theorem aux_mem_lem_979 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) (l : ι)
    {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω d) :
    derivationMvpolyDef_8 p l F ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω d := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp : (0 : ℝ) < p := by linarith
  simp only [derivationMvpolyDef_8, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.sub_mem _ ?_ ?_
  · refine aux_sym_3449 p ?_ (mvpoly_mem_lem_30 p (aux_decl_236 l) hF)
    have : 0 ≤ ω (aux_decl_236 l).1.1 * aux_sym_3308 p (aux_decl_236 l) :=
      mul_nonneg (hω l) (aux_lt_lem_377 (p := p) _).le
    linarith
  · have h := aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_2330 p (ω := ω) (aux_decl_236 l)) (p - 1))
      (mvpoly_mem_lem_30 p (auxDef_6998 l) hF)
    refine aux_sym_3449 p ?_ h
    rw [aux_eq_lem_15216, aux_eq_lem_6158, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
    have h0 : ω (aux_decl_236 l).1.1 = ω l := rfl
    have h_step_51736 : ω (auxDef_6998 l).1.1 = ω l := rfl
    rw [h0, h_step_51736]
    have e : ((p : ℝ) - 1) * (ω l * (1 / p)) = ω l - ω l / p := by
      field_simp
    have : 0 ≤ ω l / p := div_nonneg (hω l) hp.le
    rw [e]
    linarith

omit [DecidableEq ι] in
theorem aux_mem_lem_1564 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι)
    (a : ℕ) :
    (X (aux_decl_236 u) ^ p) ^ a ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine aux_sym_3449 p ?_ (aux_mem_lem_1507 (aux_mem_lem_1507 (aux_mem_lem_2330 p (ω := ω) (aux_decl_236 u)) p) a)
  rw [aux_eq_lem_15216]
  have h0 : ω (aux_decl_236 u).1.1 = ω u := rfl
  rw [h0]
  have e : (p : ℝ) * (ω u * (1 / p)) = ω u := by
    field_simp
  rw [e]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hω u).2

end AuxNs1114

section AuxNs1834

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : AuxNs426 ι)

def aux_sym_343 : Matrix V.dependent V.dependent (MvPolynomial ι ℤ) :=
  Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)

def mvpolyDef_39 : MvPolynomial ι ℤ := Classical.choose V.matrix_fld_6

def mvpolyMatrixDef_6 (l i : V.dependent) : MvPolynomial ι ℤ :=
  mvpolyDef_39 V * (aux_sym_343 V).adjugate l i

theorem mvpoly_sum_eq_lem_20 (i j : V.dependent) :
    ∑ l, mvpolyMatrixDef_6 V l i * pderiv (l : ι) (V.eqn j) = if i = j then V.Δ else 0 := by
  have hc := Classical.choose_spec V.matrix_fld_6
  have hm : ∑ l, (aux_sym_343 V).adjugate l i * aux_sym_343 V j l =
      ((aux_sym_343 V) * (aux_sym_343 V).adjugate) j i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hm
  have hs : ∑ l, mvpolyMatrixDef_6 V l i * pderiv (l : ι) (V.eqn j) =
      mvpolyDef_39 V * ∑ l, (aux_sym_343 V).adjugate l i * aux_sym_343 V j l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [mvpolyMatrixDef_6, aux_sym_343, mul_assoc]
  rw [hs, hm]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, mul_one]
    rw [mul_comm]
    exact hc.symm
  · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]

def derivationSumDef_20 [Fintype V.dependent] (i : V.dependent) :
    Derivation (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2))
      (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) :=
  ∑ l, mvpolyRingHomEvalDef_16 p (mvpolyMatrixDef_6 V l i) • derivationMvpolyDef_8 p (l : ι)

theorem sum_eq_of_derivation_lem_32 {s : Finset V.dependent}
    (f : V.dependent → Derivation (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2))
      (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2))) (x : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)) :
    (∑ l ∈ s, f l) x = ∑ l ∈ s, f l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem coeff_eq_lem_41 [Fintype V.dependent] (i j : V.dependent) :
    derivationSumDef_20 p V i ((V.aux_decl_31 p j).coeff 0) = if i = j then mvpolyRingHomEvalDef_16 p V.Δ else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  rw [derivationSumDef_20, sum_eq_of_derivation_lem_32, coeff_lem_77]
  simp_rw [Derivation.smul_apply, mvpoly_eq_lem_232, smul_eq_mul, ← map_mul, ← map_sum,
    mvpoly_sum_eq_lem_20, apply_ite (mvpolyRingHomEvalDef_16 p), map_zero]

theorem coeff_eq_lem_119 [Fintype V.dependent] (i j : V.dependent) :
    derivationSumDef_20 p V i ((V.aux_decl_31 p j).coeff 1) =
      if i = j then -((V.aux_decl_31 p j).coeff 0 ^ (p - 1) * mvpolyRingHomEvalDef_16 p V.Δ) else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  have h0 := coeff_eq_lem_41 p V i j
  rw [derivationSumDef_20, sum_eq_of_derivation_lem_32] at h0 ⊢
  simp_rw [Derivation.smul_apply, coeff_lem_9, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, mul_left_comm _ ((V.aux_decl_31 p j).coeff 0 ^ (p - 1)),
    ← Finset.mul_sum]
  simp_rw [Derivation.smul_apply, smul_eq_mul] at h0
  rw [h0]
  split_ifs <;> simp

theorem mem_of_mvpoly_lem_78 [Fintype V.dependent] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) {e : ℕ}
    (he : ∀ l, (mvpolyMatrixDef_6 V l i).totalDegree ≤ e) {F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)}
    {d : ℝ} (hF : F ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω d) :
    derivationSumDef_20 p V i F ∈ submoduleDef_45 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) ω (d + e / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [derivationSumDef_20, sum_eq_of_derivation_lem_32]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  refine aux_sym_3449 p ?_ (aux_sym_3570 (mvpoly_mem_lem_13 p hω (mvpolyMatrixDef_6 V l i))
    (aux_mem_lem_979 p (fun l => (hω l).1) (l : ι) hF))
  have : ((mvpolyMatrixDef_6 V l i).totalDegree : ℝ) / p ≤ e / p :=
    div_le_div_of_nonneg_right (by exact_mod_cast he l) hp.le
  linarith

end AuxNs1834

end aux_sym_5167.aux_sym_6953.AuxNs2225
