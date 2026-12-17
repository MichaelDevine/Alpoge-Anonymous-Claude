import Proofs.WittVector.WittMvpolyRingHom40
import Proofs.WittVector.WittPrime2

section

noncomputable section

namespace aux_sym_4781.AuxNs4956

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

variable {p : ℕ} [Fact p.Prime]

private theorem eval_eq_of_mvpoly_ring_hom_lem_2 {A S σ : Type} [CommRing A] [CommRing S] (g : A →+* S)
    (Δ : A) (u : S) (hu : u * g Δ = 1) (e : ℕ) (P : MvPolynomial σ A) (hP : P.totalDegree ≤ e)
    (Y : σ → S) : u ^ e * eval₂ g Y (aux_sym_45 Δ e P) = eval₂ g (fun l => u * Y l) P := by
  conv_rhs => rw [P.as_sum]
  rw [aux_sym_45, eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((le_totalDegree hm).trans hP)
  have aux_sym_9599 : u ^ r * g Δ ^ r = 1 := by rw [← mul_pow, hu, one_pow]
  have hum : (m.prod fun _ t => u ^ t) = u ^ m.sum fun _ t => t := Finset.prod_pow_eq_pow_sum _ _ _
  simp only [eval₂_monomial, map_mul, map_pow, mul_pow, Finsupp.prod_mul, hum, hr,
    Nat.add_sub_cancel_left, pow_add]
  linear_combination (g (P.coeff m) * u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t) * aux_sym_9599

private theorem aeval_eval_of_mvpoly_lem_3 {A S ι : Type} [CommRing A] [CommRing S] {d k : ℕ} (θ : A)
    (Δ : ℤ) (ρ' : Fin d → MvPolynomial (ι × Fin d) ℤ) (P : MvPolynomial ι A) (g : A →+* S)
    (U : ι × Fin d → S) (u : S) (hu : u * (Δ : S) = 1) (hP : P.totalDegree ≤ k)
    (hrel : ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (aux_sym_45 (Δ : A) (k + 1) P)) :
    eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P =
      u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
  rw [← eval_eq_of_mvpoly_ring_hom_lem_2 g (Δ : A) u (by rwa [map_intCast]) (k + 1) P (hP.trans k.le_succ)]
  have h := congrArg (eval₂Hom g U) hrel
  simp only [map_sum, map_mul, eval₂Hom_C, coe_eval₂Hom, eval₂_map, aeval_def, hom_eval₂,
    MvPolynomial.algebraMap_eq, eval₂Hom_comp_C, eval₂Hom_X'] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 2
  exact Subsingleton.elim _ _

private theorem witt_mvpoly_of_alg_hom_lem {K σ : Type} [CommRing K]
    (ψ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K) :
    (WittVector.map (p := p) ψ.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ K)) =
      WittVector.map C :=
  RingHom.ext fun x => WittVector.ext fun m => by simp

private theorem witt_eval_eq_of_mvpoly_lem {A R ι : Type} [CommRing A] [CommRing R] (n : ℕ)
    (g : A →+* WittVector p R) (φ : WittVector p R →+* WittVector p R) (hφ : φ.comp g = g)
    (x y : ι → WittVector p R)
    (hxy : ∀ l, WittVector.truncate n (φ (x l)) = WittVector.truncate n (y l))
    (P : MvPolynomial ι A) :
    WittVector.truncate n (φ (eval₂ g x P)) = WittVector.truncate n (eval₂ g y P) := by
  rw [hom_eval₂, hφ, hom_eval₂, hom_eval₂]
  exact congrArg (eval₂ _ · P) (funext hxy)

private theorem witt_ring_hom_lem_15 (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι) (q : Fin d) :
    WittVector.truncate n (WittVector.map (wittRingHomAlgHomDef_4 p K ι d n c).toRingHom
        (aux_sym_3790 p (fun _ : ι × Fin d => n) K (l, q))) =
      WittVector.truncate n (∑ a : Fin d,
        WittVector.map (C : K →+* AuxStruct4 K (fun _ : ι × Fin d => n)) (c q a) *
          aux_sym_3790 p (fun _ : ι × Fin d => n) K (l, a)) :=
  witt_lem_63 (K := K) (dep := fun _ : ι × Fin d => n)
    (fun q' => ∑ a : Fin d, WittVector.map (C : K →+* AuxStruct4 K (fun _ : ι × Fin d => n)) (c q'.2 a) *
      aux_sym_3790 p (fun _ : ι × Fin d => n) K (q'.1, a)) (l, q)

private theorem coeff_eq_of_witt_lem_43 {R : Type} [CommRing R] {n j : ℕ} {x y : WittVector p R}
    (h : WittVector.truncate n x = WittVector.truncate n y) (hj : j < n) :
    x.coeff j = y.coeff j := by
  simpa using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h

theorem witt_ring_hom_of_number_field_lem {F : Type} [Field F] [NumberField F] {d : ℕ} {ι κ : Type}
    (n k : ℕ) (θ : 𝓞 F) (Δ : ℤ) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (hp : ¬ (p : ℤ) ∣ Δ)
    (aux_sym_8921 : ∀ i, (ρ i).totalDegree ≤ k)
    (hrel : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (aux_sym_45 (Δ : 𝓞 F) (k + 1) (ρ i)))
    (i : κ) (q : Fin d) (j : ℕ) (hj : j < n) :
    (WittVector.map (wittRingHomAlgHomDef_4 p (aux_sym_1256.aux_sym_7932 p) ι d n
        (fun q a => Ring.inverse (Δ : WittVector p (aux_sym_1256.aux_sym_7932 p)) * σ q (θ ^ (a : ℕ)))).toRingHom
      (eval₂ ((WittVector.map C).comp (σ q))
        (fun l => aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q)) (ρ i))).coeff j =
    (∑ b : Fin d,
      WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (aux_sym_1256.aux_sym_7932 p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
      aeval (aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p)) (ρ' (i, b))).coeff j := by
  have hunit := aux_sym_4781.AuxNs265.aux_lem_16232 p (aux_sym_1256.aux_sym_7932 p) Δ hp
  have hu : WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n))
      (Ring.inverse (Δ : WittVector p (aux_sym_1256.aux_sym_7932 p))) * (Δ : WittVector p _) = 1 := by
    rw [← map_intCast (WittVector.map (p := p)
      (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n))) Δ, ← map_mul,
      Ring.inverse_mul_cancel _ hunit, map_one]
  have hE := aeval_eval_of_mvpoly_lem_3 θ Δ (fun b => ρ' (i, b)) (ρ i) ((WittVector.map C).comp (σ q))
    (aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p)) _ hu (aux_sym_8921 i) (hrel i)
  simp only [RingHom.comp_apply, map_mul, map_pow, mul_assoc, ← Finset.mul_sum] at hE ⊢
  rw [← hE]
  refine coeff_eq_of_witt_lem_43 ?_ hj
  refine witt_eval_eq_of_mvpoly_lem n _ _ ?_ _ _ (fun l => ?_) (ρ i)
  · rw [← RingHom.comp_assoc, witt_mvpoly_of_alg_hom_lem]
  · rw [witt_ring_hom_lem_15, Finset.mul_sum]
    simp only [map_mul, map_pow, mul_assoc]

theorem sum_prod_eq_of_witt_lem {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F)
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (h_step_53245 : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (hσ : ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) :
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf := by
  have := aux_sym_4781.AuxNs265.witt_lem_2 p (aux_sym_1256.aux_sym_7932 p)
  refine funext_set (fun _ => Set.range ((↑) : ℤ → WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective) fun x hx => ?_
  choose m hm using fun a => hx a (Set.mem_univ a)
  obtain rfl : x = fun a => (m a : WittVector p (aux_sym_1256.aux_sym_7932 p)) := funext fun a => (hm a).symm
  have h := hσ (∑ a : Fin d, m a • θ ^ (a : ℕ))
  rw [← h_step_53245] at h
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at h
  simp only [map_prod, map_sum, map_mul, eval_C, eval_X, eval_map]
  refine (?_ : _ = ((eval m Nf : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))).trans
    (hom_eval₂ Nf (RingHom.id ℤ) (Int.castRingHom (WittVector p (aux_sym_1256.aux_sym_7932 p))) m)
  rw [← h]
  simp only [mul_comm]

end aux_sym_4781.AuxNs4956
