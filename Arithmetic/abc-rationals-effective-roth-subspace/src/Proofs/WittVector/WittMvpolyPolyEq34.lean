import Proofs.WittVector.WittMvpolyPoly60

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial aux_sym_4249.AuxNs4096.aux_sym_9450

theorem aux_eq_lem_8657 {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) fun i c₁ c₂ => add_smul c₁ c₂ (w i)

theorem mvpoly_lem_313 {R : Type} [CommRing R] (a n : ℕ)
    {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (aux_sym_9140 a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : aux_sym_9140 a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [aux_eq_lem_8657, ← hq hu, hw]

theorem of_mvpoly_lem_21 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial
    (Fin 2) R)[X]}
    (hG : MvpolyPolyCoeffStruct2 a N G) : (mvpolyEvalDef_25 G).IsWeightedHomogeneous (aux_sym_9140 a)
      (a * N) := by
  rw [mvpolyEvalDef_25, Polynomial.eval₂_eq_sum_range, hG.natDegree_eq]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (mvpoly_lem_313 a _ (hG.coeff_fld i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (aux_sym_9140 a) (1 : Fin 3)).pow i)
  convert h using 1
  change a * N = a * (N - i) + i * a
  rw [mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]

theorem mvpoly_eq_of_ring_hom_lem_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G :
    (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvpolyEvalDef_25 G) = mvpolyEvalDef_25 (G.map (MvPolynomial.map f)) := by
  rw [mvpolyEvalDef_25, mvpolyEvalDef_25, Polynomial.hom_eval₂, Polynomial.eval₂_map,
    MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun q => by simp [MvPolynomial.map_rename]

private theorem mvpoly_eq_lem_165 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename auxDef_3504 (mvpolyEvalDef_25 G) = mvpolyEvalDef_16 G := by
  change (MvPolynomial.rename auxDef_3504).toRingHom (G.eval₂ _ _) = G.eval₂ _ _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.rename_rename]
    have hx : auxDef_3504 ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [auxDef_3504]

section aux_decl_826
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_mvpoly_lem_19 :
    (WittVector.map (mvpolyAlgHomDef_9 K).toRingHom).comp
        (WittVector.map (MvPolynomial.C : K →+* mvpolyDef_105 K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* AuxStruct4 K auxDef_7375) :=
  RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff, mvpolyAlgHomDef_9]

private theorem witt_mvpoly_lem_14 {R ι : Type} [CommRing R] (n : ℕ)
    (F : MvPolynomial ι (WittVector p R)) (s t : ι → WittVector p R)
    (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) =
      WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  exact funext h

theorem witt_eq_lem_32 (j : Fin 3) :
    WittVector.map (mvpolyAlgHomDef_9 K).toRingHom (wittMvpolyDef_11 p K j) = aux_sym_3790 p auxDef_7375 K
      (auxDef_3504 j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 =>
    simp only [wittMvpolyDef_11, aux_sym_3790, mvpolyAlgHomDef_9, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | 1 =>
    simp only [wittMvpolyDef_11, aux_sym_3790, mvpolyAlgHomDef_9, WittVector.coeff_mk]
    exact MvPolynomial.rename_X _ _
  | n + 2 => simp [wittMvpolyDef_11, aux_sym_3790]

theorem coeff_eq_of_witt_mvpoly_lem_8 (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) (i : ℕ) :
    mvpolyAlgHomDef_9 K (wittMvpolyPrimeDef_53 p K G i) = (wittMvpolyPrimeDef_4 p K G m0 0).coeff i := by
  have hu : WittVector.map (mvpolyAlgHomDef_9 K).toRingHom ∘ wittMvpolyDef_11 p K =
      aux_sym_3790 p auxDef_7375 K ∘ auxDef_3504 :=
    funext witt_eq_lem_32
  have h : mvpolyAlgHomDef_9 K (wittMvpolyPrimeDef_53 p K G i) = (WittVector.map (mvpolyAlgHomDef_9 K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyDef_11 p K)
        (mvpolyEvalDef_25 G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  rw [h, MvPolynomial.eval₂_comp_left, witt_mvpoly_lem_19, hu, wittMvpolyPrimeDef_4,
    ← MvPolynomial.eval₂_rename, mvpoly_eq_lem_165]
  rfl

theorem mvpoly_coeff_eq_of_witt_lem (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) :
    (wittMvpolyPrimeDef_4 p K G m0 1).coeff 0 = MvPolynomial.C (wittRingHomPrimeDef m0) -
      (MvPolynomial.X (auxDef_1419 3 0) * MvPolynomial.X (auxDef_1419 0 0) + MvPolynomial.X
        (auxDef_1419 4 0) * MvPolynomial.X (auxDef_1419 2 0)) := by
  have hc : ∀ x : WittVector p (AuxStruct4 K auxDef_7375), x.coeff 0 = WittVector.constantCoeff x :=
    fun _ => rfl
  have hr : mvpolyDef_220 G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [wittMvpolyPrimeDef_4, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem mvpoly_eval_eq_of_witt_lem (ζ : Fin 5 → WittVector p K) (P : mvpolyDef_105 K) :
    ev K auxDef_7375 ζ (mvpolyAlgHomDef_9 K P) = MvPolynomial.eval (wittCoeffDef_6 ζ) P := by
  rw [ev, mvpolyAlgHomDef_9, MvPolynomial.aeval_rename]
  rfl

theorem mvpoly_eval_eq_zero_of_witt_lem (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (mvpolyDef_220 G m0 0) = 0) (i : ℕ)
      (hi : i < 2) :
    MvPolynomial.eval (wittCoeffDef_6 ζ) (wittMvpolyPrimeDef_53 p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (wittCoeffDef_6 ζ))).comp
      (WittVector.map (MvPolynomial.C : K →+* mvpolyDef_105 K)) = RingHom.id (WittVector p K) :=
    RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (wittCoeffDef_6 ζ) (wittMvpolyPrimeDef_53 p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (wittCoeffDef_6 ζ)) (wittMvpolyDef_11 p K j))
      (mvpolyEvalDef_25 G)).coeff i := by
    rw [wittMvpolyPrimeDef_53, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ auxDef_3504) (mvpolyEvalDef_25 G) = 0 := by
    rw [← MvPolynomial.eval_rename, mvpoly_eq_lem_165]
    exact hζ
  have aux_sym_7858 := witt_mvpoly_lem_14 2 (mvpolyEvalDef_25 G)
    (fun j => WittVector.map (MvPolynomial.eval (wittCoeffDef_6 ζ)) (wittMvpolyDef_11 p K j))
    (ζ ∘ auxDef_3504) fun j => TruncatedWittVector.ext fun k => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [wittMvpolyDef_11, wittCoeffDef_6]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, aux_sym_7858, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _

end aux_decl_826

private theorem aux_lem_12875 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    auxDef_4596 a (auxDef_3504 v.1) * aux_sym_3308 p (auxDef_1419 (auxDef_3504 v.1) v.2) =
      (aux_sym_9031 a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;>
    simp [auxDef_4596, aux_sym_9140, aux_sym_9031, auxDef_3504, auxDef_1419, aux_sym_3308] <;>
    field_simp

private theorem aux_le_lem_4253 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (auxDef_3504 v.1) * aux_sym_3308 p (auxDef_1419 (auxDef_3504 v.1) v.2) ≤
      (aux_sym_9031 a p v : ℝ) / p := by
  rw [← aux_lem_12875 a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold aux_sym_3308; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [auxDef_4596, auxDef_3504, ha']

theorem mem_of_prime_lem_17 {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (auxDef_3504 v.1) * aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3308 p (auxDef_1419
        (auxDef_3504 v.1) v.2) ≤ (aux_sym_9031 a p v : ℝ) / p)
    {e : ℕ} {P : mvpolyDef_105 K} (hP : P.IsWeightedHomogeneous (aux_sym_9031 a p) e) :
    mvpolyAlgHomDef_9 K P ∈ submoduleDef_45 p auxDef_7375 K ω ((e : ℝ) / p) := by
  rw [submoduleDef_45, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  obtain ⟨u, rfl, hu⟩ :=
    MvPolynomial.coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hm)
  rw [Set.mem_ofPred_eq, aux_sym_377, aux_eq_lem_8657, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
    nsmul_eq_mul, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem mem_of_prime_lem_72 {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ha : 1 ≤ a)
    {e : ℕ} {P : mvpolyDef_105 K} (hP : P.IsWeightedHomogeneous (aux_sym_9031 a p) e) :
    mvpolyAlgHomDef_9 K P ∈ submoduleDef_45 p auxDef_7375 K (auxDef_4596 a) ((e : ℝ) / p) ∧
      mvpolyAlgHomDef_9 K P ∈ submoduleDef_45 p auxDef_7375 K 1 ((e : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨mem_of_prime_lem_17 _ (fun v => (aux_lem_12875 a p hp v).le) hP,
    mem_of_prime_lem_17 _ (aux_le_lem_4253 a p hp ha) hP⟩

theorem mvpoly_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    aux_sym_2528 p auxDef_7375 K (MvPolynomial.X 0) = mvpolyAlgHomDef_9 K (MvPolynomial.X (0, 0)) ^ p := by
  rw [aux_sym_2528, MvPolynomial.aeval_X, mvpolyAlgHomDef_9, MvPolynomial.rename_X]
  simp [aux_sym_3790]
  rfl

end aux_sym_4781.AuxNs6255

