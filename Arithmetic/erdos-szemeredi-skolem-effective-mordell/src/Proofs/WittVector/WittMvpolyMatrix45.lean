module
public import Proofs.MvPolynomial.MvpolyAlgHomPrime4
public import Proofs.WittVector.WittMvpolySubmodule68

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def algHomOptionDef (n : ℕ) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) →ₐ[aux_sym_1256.aux_sym_7932 p] AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Option (Fin 3) => n) :=
  rename fun v => (⟨(some (Fin.castSucc v.1.1), v.1.2), v.2⟩ : aux_sym_384 (fun _ : Option (Fin 3) => n))

def wittOptionDef (n : ℕ) : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Option (Fin 3) => n)) :=
  aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (some 2) - aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) none

def auxDef_6329 (R d : ℕ) : auxDef_7383 R → ℕ := fun l => if l = Sum.inl 2 then d else 1

def optionDef_107 : Option (Fin 3) → ℕ := fun l => if l = some 2 ∨ l = none then 1 else 0

theorem coeff_eq_lem_75 {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ} (h : j < dep l) :
    (aux_sym_3790 p dep K l).coeff j = X (⟨(l, j), h⟩ : aux_sym_384 dep) := by
  rw [aux_sym_3790, WittVector.coeff_mk, dif_pos h]
  rfl

theorem coeff_eq_zero_lem_49 {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ}
    (h : ¬ j < dep l) : (aux_sym_3790 p dep K l).coeff j = 0 := by
  simp [aux_sym_3790, h]

theorem aux_mem_lem_440 {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] (ω : ι → ℝ) (v : aux_sym_384 dep) :
    (X v : AuxStruct4 K dep) ∈ submoduleDef_85 p dep K ω (ω v.1.1 * aux_sym_3308 p v) := by
  rw [aux_iff_lem_956]
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem mem_of_alg_hom_lem_9 {ι ι' : Type} {dep : ι → ℕ} {h_step_5712 : ι' → ℕ} {K : Type} [Field K]
    (φ : AuxStruct4 K dep →ₐ[K] AuxStruct4 K h_step_5712) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : aux_sym_384 dep, φ (X v) ∈ submoduleDef_85 p h_step_5712 K ω' (ω v.1.1 * aux_sym_3308 p v)) (a : aux_sym_87 dep) (c : K) :
    φ (monomial a c) ∈ submoduleDef_85 p h_step_5712 K ω' (aux_sym_377 p ω a) := by
  classical
  have hC : φ (C c) ∈ submoduleDef_85 p h_step_5712 K ω' 0 := by
    have e : φ (C c) = C c := by simpa [algebraMap_eq] using φ.commutes c
    rw [e, aux_iff_lem_956]
    intro b hb
    rw [mem_support_iff, coeff_C] at hb
    split_ifs at hb with h0
    · subst h0
      simp [aux_sym_377]
    · exact absurd rfl hb
  have h1 : (1 : AuxStruct4 K h_step_5712) ∈ submoduleDef_85 p h_step_5712 K ω' 0 := by
    simpa using aux_mem_lem_1686 (Submodule.zero_mem _ : (0 : AuxStruct4 K h_step_5712) ∈ submoduleDef_85 p h_step_5712 K ω' 0) 0
  have key : ∀ s : Finset (aux_sym_384 dep), (∏ v ∈ s, φ (X v ^ a v)) ∈
      submoduleDef_85 p h_step_5712 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * aux_sym_3308 p v)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using h1
    · intro v s aux_sym_6589 ih
      rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
      exact aux_mem_lem_745 (by rw [map_pow]; exact aux_mem_lem_1686 (h v) _) ih
  have aux_sym_8921 : aux_sym_377 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * aux_sym_3308 p v) := by
    simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod, aux_sym_8921, ← zero_add (∑ v ∈ a.support, _)]
  exact aux_mem_lem_745 hC (key _)

theorem mem_of_alg_hom_lem_25 {ι ι' : Type} {dep : ι → ℕ} {h_step_5712 : ι' → ℕ} {K : Type} [Field K]
    (φ : AuxStruct4 K dep →ₐ[K] AuxStruct4 K h_step_5712) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : aux_sym_384 dep, φ (X v) ∈ submoduleDef_85 p h_step_5712 K ω' (ω v.1.1 * aux_sym_3308 p v)) {Q : AuxStruct4 K dep} {γ : ℝ}
    (hQ : Q ∈ submoduleDef_85 p dep K ω γ) : φ Q ∈ submoduleDef_85 p h_step_5712 K ω' γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← aux_iff_lem_956.1 hQ a ha]
  exact mem_of_alg_hom_lem_9 p φ h a _

end


section
variable (p : ℕ) [Fact p.Prime]

theorem mvpoly_aeval_eq_lem_37 {σ τ : Type} (f : σ → τ) (G : MvPolynomial σ ℤ) :
    rename f G = aeval (fun i => (X (f i) : MvPolynomial τ ℤ)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

theorem of_mvpoly_lem_130 (R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d) :
    IsWeightedHomogeneous (auxDef_6329 R d) (mvpolyDef_196 F R (Sum.inl 0)) d := by
  simp only [mvpolyDef_196, Sum.elim_inl, Matrix.cons_val_zero]
  refine IsWeightedHomogeneous.sub ?_ ?_
  · simpa [auxDef_6329] using isWeightedHomogeneous_X ℤ (auxDef_6329 R d) (Sum.inl 2 : auxDef_7383 R)
  · rw [mvpoly_aeval_eq_lem_37]
    refine AuxNs2976.aeval_of_mvpoly_lem_73 hF fun i => ?_
    have hi : auxDef_2752 R i ≠ Sum.inl 2 := by fin_cases i <;> simp [auxDef_2752, Fin.ext_iff]
    simpa [auxDef_6329, hi] using isWeightedHomogeneous_X ℤ (auxDef_6329 R d) (auxDef_2752 R i)

theorem mem_of_mvpoly_option_lem (n R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d)
    (v : aux_sym_384 (fun _ : Option (Fin 3) => n)) :
    mvpolyAlgHomPrimeDef_2 p n R F (X v) ∈ submoduleDef_85 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (fun l => (auxDef_6329 R d l : ℝ))
      (optionDef_80 d v.1.1 * aux_sym_3308 p v) := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  cases l with
  | none =>
    have h := aux_lem_31842 p (auxDef_7383 R) (auxDef_6329 R d) n d j (mvpolyDef_196 F R (Sum.inl 0))
      (of_mvpoly_lem_130 R d F hF) hj
    have e : optionDef_80 d (none : Option (Fin 3)) * aux_sym_3308 p (dep := fun _ : Option (Fin 3) => n) ⟨(none, j), hj⟩ =
        (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
      simp only [optionDef_80, aux_sym_3308]
      simp
      ring
    have hx : mvpolyAlgHomPrimeDef_2 p n R F (X ⟨(none, j), hj⟩) = (mvpolyPrimeAevalDef_18 p n R F (Sum.inl 0)).coeff j := by
      exact aeval_X _ _
    rw [e, hx]
    exact h
  | some i =>
    have e : optionDef_80 d (some i) * aux_sym_3308 p (dep := fun _ : Option (Fin 3) => n) ⟨(some i, j), hj⟩ =
        (auxDef_6329 R d (auxDef_14028 R i) : ℝ) *
          aux_sym_3308 p (dep := fun _ : auxDef_7383 R => n) ⟨(auxDef_14028 R i, j), hj⟩ := by
      have hw : optionDef_80 d (some i) = (auxDef_6329 R d (auxDef_14028 R i) : ℝ) := by
        fin_cases i <;> simp [optionDef_80, auxDef_6329, auxDef_14028, Fin.ext_iff]
      rw [hw]
      rfl
    have hx : mvpolyAlgHomPrimeDef_2 p n R F (X ⟨(some i, j), hj⟩) =
        X (R := aux_sym_1256.aux_sym_7932 p) (σ := aux_sym_384 (fun _ : auxDef_7383 R => n)) ⟨(auxDef_14028 R i, j), hj⟩ := by
      exact aeval_X _ _
    rw [e, hx]
    exact aux_mem_lem_440 p (K := aux_sym_1256.aux_sym_7932 p) (fun l => (auxDef_6329 R d l : ℝ))
      (dep := fun _ : auxDef_7383 R => n) ⟨(auxDef_14028 R i, j), hj⟩

theorem eq_of_mvpoly_lem_158 (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    (mvpolyAlgHomPrimeDef_2 p n R F).comp (algHomOptionDef p n) = algHomPrimeDef_12 p n R := by
  apply MvPolynomial.algHom_ext
  intro v
  rw [AlgHom.comp_apply]
  erw [rename_X, rename_X, aeval_X] <;> rfl

theorem witt_aeval_eq_of_mvpoly_lem {σ S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (x : σ → WittVector p S)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval (fun i => WittVector.map g (x i)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

end

section
variable (p : ℕ) [Fact p.Prime]

theorem witt_lem_31 (n R : ℕ) (i : Fin 2) :
    WittVector.map (algHomPrimeDef_12 p n R).toRingHom (aux_sym_3790 p (auxDef_9200 n) (aux_sym_1256.aux_sym_7932 p) i) =
      aux_sym_3790 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (auxDef_2752 R i) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [coeff_eq_lem_75 p (auxDef_9200 n) _ i h, coeff_eq_lem_75 p (fun _ : auxDef_7383 R => n) _ (auxDef_2752 R i) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X (R := aux_sym_1256.aux_sym_7932 p) _ _
  · rw [coeff_eq_zero_lem_49 p (auxDef_9200 n) _ i h,
      coeff_eq_zero_lem_49 p (fun _ : auxDef_7383 R => n) _ (auxDef_2752 R i) h, map_zero]

theorem witt_option_of_mvpoly_lem (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    WittVector.map (mvpolyAlgHomPrimeDef_2 p n R F).toRingHom (aux_sym_3790 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) (some 2)) =
      aux_sym_3790 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (Sum.inl 2) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [coeff_eq_lem_75 p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      coeff_eq_lem_75 p (fun _ : auxDef_7383 R => n) _ (Sum.inl 2) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  · rw [coeff_eq_zero_lem_49 p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      coeff_eq_zero_lem_49 p (fun _ : auxDef_7383 R => n) _ (Sum.inl 2) h, map_zero]

theorem coeff_eq_of_mvpoly_lem_8 (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) {j : ℕ} (hj : j < n) :
    mvpolyAlgHomPrimeDef_2 p n R F ((wittOptionDef p n).coeff j) = algHomPrimeDef_12 p n R ((wittMvpolyPrimeDef_30 p n F).coeff j) := by
  set U := aux_sym_3790 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p)
  have hg : WittVector.truncate n (WittVector.map (mvpolyAlgHomPrimeDef_2 p n R F).toRingHom
      (aux_sym_3790 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) none)) =
      WittVector.truncate n (mvpolyPrimeAevalDef_18 p n R F (Sum.inl 0)) := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
      coeff_eq_lem_75 p (fun _ : Option (Fin 3) => n) _ none i.2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  have hrel : mvpolyPrimeAevalDef_18 p n R F (Sum.inl 0) = U (Sum.inl 2) - aeval (fun i => U (auxDef_2752 R i)) F := by
    simp only [mvpolyPrimeAevalDef_18, mvpolyDef_196, Sum.elim_inl, Matrix.cons_val_zero, map_sub, aeval_X, aeval_rename]
    rfl
  have aux_sym_4336 : WittVector.map (algHomPrimeDef_12 p n R).toRingHom (wittMvpolyPrimeDef_30 p n F) = aeval (fun i => U (auxDef_2752 R i)) F := by
    rw [wittMvpolyPrimeDef_30, witt_aeval_eq_of_mvpoly_lem]
    simp only [witt_lem_31, U]
  calc mvpolyAlgHomPrimeDef_2 p n R F ((wittOptionDef p n).coeff j)
      = (WittVector.map (mvpolyAlgHomPrimeDef_2 p n R F).toRingHom (wittOptionDef p n)).coeff j :=
        (WittVector.map_coeff _ _ _).symm
    _ = (WittVector.truncate n (WittVector.map (mvpolyAlgHomPrimeDef_2 p n R F).toRingHom (wittOptionDef p n))).coeff ⟨j, hj⟩ :=
        by rw [WittVector.coeff_truncate]
    _ = (WittVector.truncate n (U (Sum.inl 2) - mvpolyPrimeAevalDef_18 p n R F (Sum.inl 0))).coeff ⟨j, hj⟩ := by
        rw [wittOptionDef, map_sub, map_sub, map_sub, hg, witt_option_of_mvpoly_lem]
    _ = (U (Sum.inl 2) - mvpolyPrimeAevalDef_18 p n R F (Sum.inl 0)).coeff j := by
        rw [WittVector.coeff_truncate]
    _ = algHomPrimeDef_12 p n R ((wittMvpolyPrimeDef_30 p n F).coeff j) := by
        rw [hrel, sub_sub_cancel, ← aux_sym_4336, WittVector.map_coeff]
        rfl

end

section
variable (p : ℕ) [Fact p.Prime]

theorem coeff_option_mem_lem_2 (n : ℕ) {j : ℕ} (hj : j < n) :
    (wittOptionDef p n).coeff j ∈
      submoduleDef_85 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) optionDef_31 ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have h1 : IsWeightedHomogeneous optionDef_107 (X (some 2) : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [optionDef_107] using isWeightedHomogeneous_X ℤ optionDef_107 (some 2 : Option (Fin 3))
  have h2 : IsWeightedHomogeneous optionDef_107 (X none : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [optionDef_107] using isWeightedHomogeneous_X ℤ optionDef_107 (none : Option (Fin 3))
  have h := aux_lem_31842 p (Option (Fin 3)) optionDef_107 n 1 j _ (h1.sub h2) hj
  have e1 : aeval (aux_sym_3790 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p))
      (X (some 2) - X none : MvPolynomial (Option (Fin 3)) ℤ) = wittOptionDef p n := by
    simp [wittOptionDef]
  have e2 : (fun l => (optionDef_107 l : ℝ)) = optionDef_31 := by
    funext l
    simp only [optionDef_107, optionDef_31]
    split_ifs <;> simp
  rw [e1, e2, Nat.cast_one, one_mul] at h
  exact h

theorem aux_lem_477 (n R t : ℕ) (F : MvPolynomial (Fin 2) ℤ) {B : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n)}
    (hB : B ∈ wittIdealPrimeDef p (aux_sym_1256.aux_sym_7932 p) (auxDef_9200 n) n (wittMvpolyPrimeDef_30 p n F) t) :
    ∃ Q ∈ submoduleDef_52 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) optionDef_31 t,
      mvpolyAlgHomPrimeDef_2 p n R F Q = algHomPrimeDef_12 p n R B := by
  have hnn : ∀ l, 0 ≤ optionDef_31 l := fun l => by
    simp only [optionDef_31]
    split_ifs <;> norm_num
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨aux_sym_9422, h_step_37183, rfl⟩ := hx
    refine ⟨ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (fun _ => wittOptionDef p n) aux_sym_9422, ?_, ?_⟩
    · rw [aux_sym_9422.as_sum, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hm := mem_of_alg_hom_lem_9 p (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (fun _ => wittOptionDef p n))
        (ω := 1) (ω' := optionDef_31) (fun v => by
          have e : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (fun _ => wittOptionDef p n) (X v) =
              (wittOptionDef p n).coeff v.1.2 := aeval_X _ _
          rw [e]
          simpa [aux_sym_3308] using coeff_option_mem_lem_2 p n v.2) a (aux_sym_9422.coeff a)
      rw [aux_iff_lem_1923]
      intro b hb
      rw [aux_iff_lem_956.1 hm b hb]
      exact aux_iff_lem_1923.1 h_step_37183 a ha
    · have hc : (mvpolyAlgHomPrimeDef_2 p n R F).comp (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (fun _ => wittOptionDef p n)) =
          (algHomPrimeDef_12 p n R).comp (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Unit => n) (fun _ => wittMvpolyPrimeDef_30 p n F)) := by
        apply MvPolynomial.algHom_ext
        intro v
        rw [AlgHom.comp_apply, AlgHom.comp_apply]
        erw [aeval_X, aeval_X]
        exact coeff_eq_of_mvpoly_lem_8 p n R F v.2
      exact AlgHom.congr_fun hc aux_sym_9422
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    obtain ⟨Q', hQ', h_step_34435⟩ := hy
    exact ⟨Q + Q', add_mem hQ hQ', by rw [map_add, map_add, hQx, h_step_34435]⟩
  | smul c x _ hx =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    refine ⟨algHomOptionDef p n c * Q, ?_, ?_⟩
    · have h0 : algHomOptionDef p n c ∈ submoduleDef_52 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) optionDef_31 0 :=
        aux_iff_lem_1923.2 fun b _ => aux_le_lem_931 hnn b
      simpa using aux_mem_lem_766 h0 hQ
    · rw [map_mul, ← AlgHom.comp_apply, eq_of_mvpoly_lem_158, hQx, smul_eq_mul, map_mul]

end

theorem aux_lem_26858 : mvpolyPrimeOptionDef_3 := by
  intro p _ n d t R F A E hF hA h_step_31185
  classical
  obtain ⟨Q, h_step_40429, h_step_31429⟩ := aux_lem_477 p n R t F h_step_31185
  set aux_sym_8461 := ∑ a ∈ Q.support.filter (fun a => aux_sym_377 p (optionDef_80 d) a = E), monomial a (Q.coeff a) with h_step_852
  set h_step_18045 := ∑ a ∈ Q.support.filter (fun a => ¬ aux_sym_377 p (optionDef_80 d) a = E), monomial a (Q.coeff a) with h_step_37700
  have hsplit : Q = aux_sym_8461 + h_step_18045 := by
    rw [h_step_852, h_step_37700, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have hgr := mem_of_mvpoly_option_lem p n R d F hF
  have hsupp : ∀ (a : aux_sym_87 (fun _ : Option (Fin 3) => n)) (c : aux_sym_1256.aux_sym_7932 p),
      ∀ b ∈ (monomial a c : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Option (Fin 3) => n)).support, b = a :=
    fun a c b hb => Finset.mem_singleton.1 (support_monomial_subset hb)
  have h_step_25420 : aux_sym_8461 ∈ submoduleDef_85 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) (optionDef_80 d) E := by
    rw [h_step_852]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [aux_iff_lem_956]
    intro b hb
    rw [hsupp a _ b hb]
    exact (Finset.mem_filter.1 ha).2
  have h_step_8523 : aux_sym_8461 ∈ submoduleDef_52 p (fun _ : Option (Fin 3) => n) (aux_sym_1256.aux_sym_7932 p) optionDef_31 t := by
    rw [h_step_852]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [aux_iff_lem_1923]
    intro b hb
    rw [hsupp a _ b hb]
    exact aux_iff_lem_1923.1 h_step_40429 a (Finset.mem_filter.1 ha).1
  refine ⟨aux_sym_8461, Submodule.mem_inf.2 ⟨h_step_25420, h_step_8523⟩, ?_⟩
  have aux_sym_5044 : algHomPrimeDef_12 p n R A ∈
      submoduleDef_85 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (fun l => (auxDef_6329 R d l : ℝ)) E := by
    refine mem_of_alg_hom_lem_25 p (algHomPrimeDef_12 p n R) (ω := 1) (fun v => ?_) hA
    obtain ⟨⟨i, j⟩, hj⟩ := v
    have hw : (auxDef_6329 R d (auxDef_2752 R i) : ℝ) = 1 := by
      fin_cases i <;> simp [auxDef_6329, auxDef_2752, Fin.ext_iff]
    have hx : algHomPrimeDef_12 p n R (X ⟨(i, j), hj⟩) =
        X (R := aux_sym_1256.aux_sym_7932 p) (σ := aux_sym_384 (fun _ : auxDef_7383 R => n)) ⟨(auxDef_2752 R i, j), hj⟩ :=
      rename_X (R := aux_sym_1256.aux_sym_7932 p) _ _
    have key := aux_mem_lem_440 p (K := aux_sym_1256.aux_sym_7932 p) (fun l => (auxDef_6329 R d l : ℝ))
      (dep := fun _ : auxDef_7383 R => n) ⟨(auxDef_2752 R i, j), hj⟩
    rw [hx]
    convert key using 2
    show (1 : Fin 2 → ℝ) i * _ = (auxDef_6329 R d (auxDef_2752 R i) : ℝ) * _
    rw [hw]
    rfl
  have h_step_17643 : mvpolyAlgHomPrimeDef_2 p n R F aux_sym_8461 ∈
      submoduleDef_85 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) (fun l => (auxDef_6329 R d l : ℝ)) E :=
    mem_of_alg_hom_lem_25 p (mvpolyAlgHomPrimeDef_2 p n R F) hgr h_step_25420
  have h_step_39614 : mvpolyAlgHomPrimeDef_2 p n R F h_step_18045 ∈ restrictSupport (aux_sym_1256.aux_sym_7932 p)
      {b | aux_sym_377 p (fun l => (auxDef_6329 R d l : ℝ)) b ≠ E} := by
    rw [h_step_37700, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 := mem_of_alg_hom_lem_9 p (mvpolyAlgHomPrimeDef_2 p n R F) hgr a (Q.coeff a)
    rw [mem_restrictSupport_iff]
    intro b hb
    rw [Set.mem_setOf_eq, aux_iff_lem_956.1 h1 b hb]
    exact (Finset.mem_filter.1 ha).2
  have hsum : mvpolyAlgHomPrimeDef_2 p n R F aux_sym_8461 + mvpolyAlgHomPrimeDef_2 p n R F h_step_18045 = algHomPrimeDef_12 p n R A := by
    rw [← map_add, ← hsplit, h_step_31429]
  have aux_sym_5944 : mvpolyAlgHomPrimeDef_2 p n R F aux_sym_8461 - algHomPrimeDef_12 p n R A = -mvpolyAlgHomPrimeDef_2 p n R F h_step_18045 := by
    rw [← hsum]
    ring
  have aux_sym_1266 := sub_mem h_step_17643 aux_sym_5044
  have hZ2 : mvpolyAlgHomPrimeDef_2 p n R F aux_sym_8461 - algHomPrimeDef_12 p n R A ∈ restrictSupport (aux_sym_1256.aux_sym_7932 p)
      {b | aux_sym_377 p (fun l => (auxDef_6329 R d l : ℝ)) b ≠ E} := by
    rw [aux_sym_5944]
    exact neg_mem h_step_39614
  have h_step_1054 : mvpolyAlgHomPrimeDef_2 p n R F aux_sym_8461 - algHomPrimeDef_12 p n R A = 0 := by
    ext b
    rw [MvPolynomial.coeff_zero]
    by_contra aux_sym_8036
    have hb : b ∈ (mvpolyAlgHomPrimeDef_2 p n R F aux_sym_8461 - algHomPrimeDef_12 p n R A).support := mem_support_iff.2 aux_sym_8036
    exact ((mem_restrictSupport_iff _).1 hZ2 (Finset.mem_coe.2 hb)) (aux_iff_lem_956.1 aux_sym_1266 b hb)
  exact sub_eq_zero.1 h_step_1054

end aux_sym_5167.AuxNs191
