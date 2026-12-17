import Proofs.WittVector.WittMvpolyPoly19

noncomputable section
namespace aux_sym_5167.D
open Polynomial aux_sym_4249.AuxNs4096.aux_sym_9450

theorem aux_eq_lem_8657 {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) (fun i c₁ c₂ => add_smul c₁ c₂ (w i))

theorem mvpoly_lem_2 {R : Type} [CommRing R] (a n : ℕ) {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (aux_sym_9490 a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : aux_sym_9490 a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [aux_eq_lem_8657, ← hq hu, hw]

theorem of_mvpoly_lem_426 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : AuxNs6769 a N G) : (mvpolyEvalDef_53 G).IsWeightedHomogeneous (aux_sym_9490 a) (a * N) := by
  rw [mvpolyEvalDef_53, Polynomial.eval₂_eq_sum_range, hG.deg]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (mvpoly_lem_2 a _ (hG.hom i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (aux_sym_9490 a) (1 : Fin 3)).pow i)
  have e : a * (N - i) + i • aux_sym_9490 a 1 = a * N := by
    change a * (N - i) + i • a = a * N
    rw [smul_eq_mul, mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]
  rw [e] at h
  exact h

theorem mvpoly_eq_of_ring_hom_lem_20 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvpolyEvalDef_53 G) = mvpolyEvalDef_53 (G.map (MvPolynomial.map f)) := by
  simp only [mvpolyEvalDef_53]
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine RingHom.ext fun q => ?_
  simp [MvPolynomial.map_rename]

theorem mvpoly_eq_lem_32 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename auxDef_9292 (mvpolyEvalDef_53 G) = auxDef_1973 G := by
  simp only [mvpolyEvalDef_53, auxDef_1973]
  change (MvPolynomial.rename auxDef_9292).toRingHom (G.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    have hx : auxDef_9292 ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [auxDef_9292]

section aux_decl_826
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_eq_lem_30 (j : Fin 3) :
    WittVector.map (mvpolyAlgHomDef_21 K).toRingHom (aux_sym_10939 p K j) = aux_sym_3790 p aux_decl_560 K (auxDef_9292 j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 => simp [aux_sym_10939, aux_sym_3790, mvpolyAlgHomDef_21, aux_sym_1184]; exact MvPolynomial.rename_X _ _
  | 1 => simp [aux_sym_10939, aux_sym_3790, mvpolyAlgHomDef_21, aux_sym_1184]; exact MvPolynomial.rename_X _ _
  | n + 2 => simp [aux_sym_10939, aux_sym_3790]

theorem witt_mvpoly_lem_4 :
    (WittVector.map (mvpolyAlgHomDef_21 K).toRingHom).comp (WittVector.map (MvPolynomial.C : K →+* aux_sym_1455 K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* AuxStruct4 K aux_decl_560) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff, mvpolyAlgHomDef_21]

theorem coeff_eq_of_witt_mvpoly_lem_9 (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (i : ℕ) :
    mvpolyAlgHomDef_21 K (aux_sym_3521 p K G i) = (wittMvpolyPrimeDef_32 p K G m0 0).coeff i := by
  have h : mvpolyAlgHomDef_21 K (aux_sym_3521 p K G i) = (WittVector.map (mvpolyAlgHomDef_21 K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyEvalDef_53 G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (mvpolyAlgHomDef_21 K).toRingHom ∘ aux_sym_10939 p K = aux_sym_3790 p aux_decl_560 K ∘ auxDef_9292 :=
    funext fun j => witt_eq_lem_30 j
  rw [h, MvPolynomial.eval₂_comp_left, witt_mvpoly_lem_4, hu, wittMvpolyPrimeDef_32, ← MvPolynomial.eval₂_rename,
    mvpoly_eq_lem_32]
  rfl

theorem mvpoly_coeff_eq_of_witt_lem_3 (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    (wittMvpolyPrimeDef_32 p K G m0 1).coeff 0 = MvPolynomial.C (aux_decl_983 m0) -
      (MvPolynomial.X (aux_sym_1184 3 0) * MvPolynomial.X (aux_sym_1184 0 0) + MvPolynomial.X (aux_sym_1184 4 0) * MvPolynomial.X (aux_sym_1184 2 0)) := by
  have hc : ∀ x : WittVector p (AuxStruct4 K aux_decl_560), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : aux_sym_7793 G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [wittMvpolyPrimeDef_32, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem mvpoly_eval_eq_of_witt_lem_2 (ζ : Fin 5 → WittVector p K) (P : aux_sym_1455 K) :
    ev K aux_decl_560 ζ (mvpolyAlgHomDef_21 K P) = MvPolynomial.eval (wittCoeffDef_4 ζ) P := by
  rw [ev, mvpolyAlgHomDef_21, MvPolynomial.aeval_rename]
  rfl

theorem witt_mvpoly_lem_14 {R ι : Type} [CommRing R] (n : ℕ) (F : MvPolynomial ι (WittVector p R))
    (s t : ι → WittVector p R) (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) = WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  exact h j

theorem mvpoly_eval_eq_zero_of_witt_lem_3 (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (aux_sym_7793 G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (wittCoeffDef_4 ζ) (aux_sym_3521 p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (wittCoeffDef_4 ζ))).comp (WittVector.map (MvPolynomial.C : K →+* aux_sym_1455 K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (wittCoeffDef_4 ζ) (aux_sym_3521 p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (wittCoeffDef_4 ζ)) (aux_sym_10939 p K j)) (mvpolyEvalDef_53 G)).coeff i := by
    rw [aux_sym_3521, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ auxDef_9292) (mvpolyEvalDef_53 G) = 0 := by
    rw [← MvPolynomial.eval_rename, mvpoly_eq_lem_32]
    exact hζ
  have aux_sym_7858 := witt_mvpoly_lem_14 2 (mvpolyEvalDef_53 G)
    (fun j => WittVector.map (MvPolynomial.eval (wittCoeffDef_4 ζ)) (aux_sym_10939 p K j)) (ζ ∘ auxDef_9292) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [aux_sym_10939, wittCoeffDef_4]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, aux_sym_7858, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end aux_decl_826

theorem aux_eq_lem_14389 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a (auxDef_9292 v.1) * aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3308 p (aux_sym_1184 (auxDef_9292 v.1) v.2) = (aux_sym_2875 a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, aux_sym_9490, aux_sym_2875, auxDef_9292, aux_sym_1184, aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3308] <;>
    field_simp

theorem aux_le_lem_4829 (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (auxDef_9292 v.1) * aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3308 p (aux_sym_1184 (auxDef_9292 v.1) v.2) ≤
      (aux_sym_2875 a p v : ℝ) / p := by
  rw [← aux_eq_lem_14389 a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3308; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [wt, auxDef_9292, ha']

theorem mem_of_prime_lem_35 {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (auxDef_9292 v.1) * aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_3308 p (aux_sym_1184 (auxDef_9292 v.1) v.2) ≤ (aux_sym_2875 a p v : ℝ) / p)
    {e : ℕ} {P : aux_sym_1455 K} (hP : P.IsWeightedHomogeneous (aux_sym_2875 a p) e) :
    mvpolyAlgHomDef_21 K P ∈ submoduleDef_45 p aux_decl_560 K ω ((e : ℝ) / p) := by
  rw [submoduleDef_45, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => aux_sym_1184 (auxDef_9292 v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, aux_sym_4249.AuxNs4096.aux_sym_9450.aux_sym_377, aux_eq_lem_8657, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem mvpoly_eq_of_prime_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    aux_sym_2528 p aux_decl_560 K (MvPolynomial.X 0) = mvpolyAlgHomDef_21 K (MvPolynomial.X (0, 0)) ^ p := by
  rw [aux_sym_2528, MvPolynomial.aeval_X, mvpolyAlgHomDef_21, MvPolynomial.rename_X]
  simp [aux_sym_3790]
  rfl

theorem aux_lem_4211 : wittMvpolyPrimeDef_29 := by
  intro p _ K _ a N G m0 ζ hG
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨of_mvpoly_lem_426 hG, mvpoly_eq_of_ring_hom_lem_20 aux_decl_983 G, fun i _ => coeff_eq_of_witt_mvpoly_lem_9 G m0 i,
    mvpoly_coeff_eq_of_witt_lem_3 G m0, mvpoly_eval_eq_of_witt_lem_2 ζ, fun h i hi => mvpoly_eval_eq_zero_of_witt_lem_3 G m0 ζ h i hi,
    fun ha _ _ hP => ⟨mem_of_prime_lem_35 _ (fun v => (aux_eq_lem_14389 a p hp v).le) hP,
      mem_of_prime_lem_35 _ (aux_le_lem_4829 a p hp ha) hP⟩, mvpoly_eq_of_prime_lem_2⟩

end aux_sym_5167.D
