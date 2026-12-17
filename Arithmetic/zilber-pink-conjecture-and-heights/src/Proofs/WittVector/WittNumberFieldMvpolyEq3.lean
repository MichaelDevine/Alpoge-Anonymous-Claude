module
public import Proofs.WittVector.WittNumberFieldMvpoly27
public import Proofs.WittVector.WittDerivationMvpolyEq9
public import Proofs.WittVector.WittMvpolyRingHom50

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
namespace WittNumberFieldNs5
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

theorem eval_eq_of_mvpoly_ring_hom_lem_29 {A S σ' : Type} [CommRing A] [CommRing S] (g : A →+* S) (Δ : A) (u : S)
    (hu : u * g Δ = 1) (e : ℕ) (P : MvPolynomial σ' A) (hP : P.totalDegree ≤ e) (Y : σ' → S) :
    u ^ e * eval₂ g Y (aux_sym_5556 Δ e P) = eval₂ g (fun l => u * Y l) P := by
  unfold aux_sym_5556
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial, map_mul, map_pow]
  have hs : (m.sum fun _ t => t) ≤ e := (le_totalDegree hm).trans hP
  have aux_sym_8200 : (m.prod fun l t => (u * Y l) ^ t) = u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t := by
    simp only [mul_pow]
    rw [Finsupp.prod_mul]
    congr 1
    unfold Finsupp.prod Finsupp.sum
    rw [Finset.prod_pow_eq_pow_sum]
  rw [aux_sym_8200]
  have he : u ^ e = u ^ (m.sum fun _ t => t) * u ^ (e - m.sum fun _ t => t) := by
    rw [← pow_add, Nat.add_sub_cancel' hs]
  have h1 : u ^ (e - m.sum fun _ t => t) * g Δ ^ (e - m.sum fun _ t => t) = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [he]
  linear_combination (g (P.coeff m) * u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t) * h1

theorem aeval_eval_of_mvpoly_lem_15 {A S ι : Type} [CommRing A] [CommRing S] {d k : ℕ} (θ : A) (Δ : ℤ)
    (ρ' : Fin d → MvPolynomial (ι × Fin d) ℤ) (P : MvPolynomial ι A)
    (g : A →+* S) (U : ι × Fin d → S) (u : S) (hu : u * (Δ : S) = 1) (hP : P.totalDegree ≤ k)
    (hrel : ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (aux_sym_5556 (Δ : A) (k + 1) P)) :
    eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P =
      u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
  have hu' : u * g (Δ : A) = 1 := by rw [map_intCast]; exact hu
  have h := congrArg (eval₂Hom g U) hrel
  have hL : eval₂Hom g U (∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b)) =
      ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, eval₂Hom_C, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 2
    exact Subsingleton.elim _ _
  have hR : eval₂Hom g U (aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (aux_sym_5556 (Δ : A) (k + 1) P)) =
      eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (aux_sym_5556 (Δ : A) (k + 1) P) := by
    rw [aeval_def, hom_eval₂, MvPolynomial.algebraMap_eq, eval₂Hom_comp_C]
    congr 1
    funext l
    simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
  rw [hL, hR] at h
  calc eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P
      = u ^ (k + 1) * eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (aux_sym_5556 (Δ : A) (k + 1) P) :=
        (eval_eq_of_mvpoly_ring_hom_lem_29 g (Δ : A) u hu' (k + 1) P (hP.trans (Nat.le_succ k)) _).symm
    _ = u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by rw [h]

variable {p : ℕ} [Fact p.Prime]

theorem witt_lem_19 (Δ : ℤ) (h : ¬ (p : ℤ) ∣ Δ) : IsUnit (Δ : WittVector p (aux_sym_1256.aux_sym_7932 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (Δ : WittVector p (aux_sym_1256.aux_sym_7932 p)).coeff 0 = (Δ : aux_sym_1256.aux_sym_7932 p) := by
    have := map_intCast (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)) Δ
    rwa [WittVector.constantCoeff_apply] at this
  rw [h0]
  intro hz
  exact h ((CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p Δ).1 hz)

theorem witt_mvpoly_of_alg_hom_lem_2 {K σ' : Type} [CommRing K] (ψ : MvPolynomial σ' K →ₐ[K] MvPolynomial σ' K) :
    (WittVector.map (p := p) ψ.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ' K)) =
      WittVector.map C := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff]
  have := ψ.commutes (x.coeff m)
  rw [MvPolynomial.algebraMap_eq] at this
  exact this

theorem witt_eval_eq_of_mvpoly_lem_6 {A R ι : Type} [CommRing A] [CommRing R] (n : ℕ) (g : A →+* WittVector p R)
    (φ : WittVector p R →+* WittVector p R) (hφ : φ.comp g = g) (x y : ι → WittVector p R)
    (hxy : ∀ l, WittVector.truncate n (φ (x l)) = WittVector.truncate n (y l)) (P : MvPolynomial ι A) :
    WittVector.truncate n (φ (eval₂ g x P)) = WittVector.truncate n (eval₂ g y P) := by
  rw [hom_eval₂ P g φ x, hφ, hom_eval₂, hom_eval₂]
  congr 1
  funext l
  exact hxy l

theorem witt_ring_hom_lem_14 (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (l : ι) (q : Fin d) :
    WittVector.truncate n (WittVector.map (wittRingHomAlgHomDef_4 p K ι d n c).toRingHom (aux_sym_3790 p (fun _ : ι × Fin d => n) K (l, q))) =
      WittVector.truncate n (∑ a : Fin d, WittVector.map (C : K →+* AuxStruct4 K (fun _ : ι × Fin d => n)) (c q a) *
        aux_sym_3790 p (fun _ : ι × Fin d => n) K (l, a)) :=
by
  have h := witt_lem_63 (K := K) (dep := fun _ : ι × Fin d => n)
    (fun q' : ι × Fin d => ∑ a : Fin d, WittVector.map (C : K →+* AuxStruct4 K (fun _ : ι × Fin d => n)) (c q'.2 a) *
      aux_sym_3790 p (fun _ : ι × Fin d => n) K (q'.1, a)) (l, q)
  unfold wittRingHomAlgHomDef_4
  exact h

end WittNumberFieldNs5

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField WittNumberFieldNs5 in
theorem aux_lem_29416 : wittNumberFieldMvpolyDef_5 := by
  intro F _ _ d ι κ n k θ f Δ co ρ' ρ p _ σ _hT h_step_3224 aux_sym_8921 hrel i q j hj
  have hunit := witt_lem_19 (p := p) Δ h_step_3224
  have hu : WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n))
      (Ring.inverse (Δ : WittVector p (aux_sym_1256.aux_sym_7932 p))) *
      (Δ : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n))) = 1 := by
    rw [← map_intCast (WittVector.map (p := p) (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n))) Δ,
      ← map_mul, Ring.inverse_mul_cancel _ hunit, map_one]
  have hE := aeval_eval_of_mvpoly_lem_15 θ Δ (fun b => ρ' (i, b)) (ρ i)
    ((WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n))).comp (σ q))
    (aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p)) _ hu (aux_sym_8921 i) (hrel i)
  beta_reduce at hE
  refine AuxNs5079.witt_coeff_iff_lem_4.1 ?_ j hj
  have hR : (∑ b : Fin d, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (aux_sym_1256.aux_sym_7932 p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p)) (ρ' (i, b))) =
      WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (aux_sym_1256.aux_sym_7932 p))) ^ (k + 1) *
        ∑ b : Fin d, ((WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n))).comp
          (σ q)) (θ ^ (b : ℕ)) * aeval (aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p)) (ρ' (i, b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_pow, RingHom.comp_apply, mul_assoc]
  rw [hR, ← hE]
  refine witt_eval_eq_of_mvpoly_lem_6 n _ _ ?_ _ _ (fun l => ?_) (ρ i)
  · rw [← RingHom.comp_assoc, witt_mvpoly_of_alg_hom_lem_2]
  · rw [witt_ring_hom_lem_14]
    refine congrArg (WittVector.truncate (p := p) n) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, RingHom.comp_apply, mul_assoc]

end aux_sym_5167
