module
public import Proofs.WittVector.WittMvpolyRingHomEq7

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs272
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.V.aux_sym_286
open aux_sym_5167.aux_sym_10678.Core (AuxNs400 AuxNs4661)

namespace AuxNs827
open AuxNs140

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B)

theorem aux_lem_30006 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S} {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : aux_decl_954 𝓜 c T Θ v) :
    aux_decl_954 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, aux_sym_636 (fun g => f (c g)) (fun i => f (T i)) P = f (aux_sym_636 c T P) := fun P => by
    rw [aux_sym_636, aux_sym_636, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, mvpolyPolyEvalDef_14 (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (mvpolyPolyEvalDef_14 c T Θ a) := fun a => by
    rw [mvpolyPolyEvalDef_14, mvpolyPolyEvalDef_14, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero], fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem of_mvpoly_ideal_lem_42 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : AuxNs1139 I c) : AuxNs1139 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _


end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem mvpoly_alg_hom_eq_lem_47 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (Q : AuxStruct4 K dep) :
    ev K dep (aux_sym_3790 p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (aux_sym_3790 p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [aux_lem_23598, AuxNs5079.coeff_lem_88 (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem ring_hom_eq_lem_88 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (z : aux_sym_3628 p ι S)
    (Q : AuxStruct4 K dep) : ev K dep (aux_sym_3628.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (aux_eq_lem_16167 (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def idealDef_51 : Ideal (AuxStruct4 S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ aux_sym_377 p 1 J})

abbrev auxDef_5165 : Type := AuxStruct4 S (fun _ : Fin s => n) ⧸ idealDef_51 p S s n t

def idealDef_65 : aux_sym_3628 p (Fin s) (auxDef_5165 p S s n t) := aux_sym_3628.map (Ideal.Quotient.mk _) (aux_sym_3790 p _ S)

def wittRingHomAlgHomDef_3 : WittVector p S →+* WittVector p (auxDef_5165 p S s n t) := WittVector.map (algebraMap S _)

variable {p S s n t}

theorem mvpoly_ideal_lem_23 {K : Type} [CommRing K] [Algebra K S] (Q : AuxStruct4 K fun _ : Fin s => n) :
    ev K _ (idealDef_65 p S s n t) Q = Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← mvpoly_alg_hom_eq_lem_47 p]
  exact (aux_eq_lem_16167 (Ideal.Quotient.mkₐ K (idealDef_51 p S s n t)) (aux_sym_3790 p _ S) Q).symm

theorem ideal_alg_hom_lem (x : S) : Ideal.Quotient.mk (idealDef_51 p S s n t) (C x) = algebraMap S (auxDef_5165 p S s n t) x := rfl

theorem coeff_eq_of_ideal_lem_2 {P P' : AuxStruct4 S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (idealDef_51 p S s n t) P = Ideal.Quotient.mk _ P') {J : aux_sym_87 fun _ : Fin s => n}
    (aux_sym_5952 : aux_sym_377 p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, idealDef_51, mem_ideal_span_monomial_image] at h
  by_contra aux_sym_8036
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 aux_sym_8036)
  have : aux_sym_377 p 1 J' ≤ aux_sym_377 p 1 J := by
    rw [← add_tsub_cancel_of_le hle, aux_lem_25787]
    exact le_add_of_nonneg_right (aux_le_lem_931 (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ aux_sym_377 p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : aux_sym_371 Φ B s)

variable (n) in
def auxDef_4861 (v : aux_sym_3628 p Φ S) (u : Bool → (WittVector p S)ˣ) :
    AuxStruct4 (AuxStruct4 K fun _ : Φ => n) (fun _ : AuxStruct14 Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.aux_sym_8097 𝓜 v u x.1.1).coeff x.1.2

variable (t) in
def idealDef_59 (v : aux_sym_3628 p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (AuxStruct4 (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : AuxStruct14 Φ s => n) fun _ : Fin s => n) →ₐ[K] auxDef_5165 p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (auxDef_4861 𝓜 n κ v u))

theorem witt_mvpoly_lem_11 (v : aux_sym_3628 p Φ S) (u : Bool → (WittVector p S)ˣ) (P : AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : Fin s => n) :
    idealDef_59 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (auxDef_5165 p S s n t)) (v f)).toRingHom
        (fun x : aux_sym_384 (fun _ : Fin s => n) => (idealDef_65 p S s n t x.1.1).coeff x.1.2) P := by
  have h : (idealDef_59 (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (auxDef_5165 p S s n t)) (v f)).toRingHom
        (fun x : aux_sym_384 (fun _ : Fin s => n) => (idealDef_65 p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [idealDef_59, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, auxDef_4861, aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, ideal_alg_hom_lem]
      exact (aux_eq_lem_16167 (IsScalarTower.toAlgHom K S (auxDef_5165 p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [idealDef_59, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk, idealDef_65, aux_sym_3628.map,
        WittVector.map_coeff, AuxNs5079.coeff_lem_88]
  exact DFunLike.congr_fun h P

def wittCoeffEvalDef {A : Type} [CommRing A] [Algebra K A] (ρ : aux_sym_3628 p Φ (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : Fin s => n))
    (w : aux_sym_3628 p Φ A) (ε : aux_sym_3628 p (Fin s) A) : aux_sym_3628 p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : aux_sym_384 (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

theorem witt_lem_21 (v : aux_sym_3628 p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : aux_sym_3628 p Φ (AuxStruct4 (AuxStruct4 K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (idealDef_59 (K := K) (n := n) 𝓜 t κ v u).toRingHom (auxDef_8061 p n ρ f) =
      wittCoeffEvalDef ρ (fun g => wittRingHomAlgHomDef_3 p S s n t (v g)) (idealDef_65 p S s n t) f := by
  rw [auxDef_8061, map_add, map_one, wittCoeffEvalDef]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact witt_mvpoly_lem_11 𝓜 κ v u _

theorem witt_eq_lem_13 (v : aux_sym_3628 p Φ S) (u : Bool → (WittVector p S)ˣ) (i : AuxStruct14 Φ s) :
    WittVector.truncate n (WittVector.map (idealDef_59 (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (auxDef_8576 p n i)) = WittVector.truncate n (wittRingHomAlgHomDef_3 p S s n t (κ.aux_sym_8097 𝓜 v u i)) := by
  refine AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => ?_
  rw [WittVector.map_coeff, wittRingHomAlgHomDef_3, WittVector.map_coeff, auxDef_8576, aux_sym_3628.map, WittVector.map_coeff,
    AuxNs5079.coeff_eq_lem_45 (dep := fun _ : AuxStruct14 Φ s => n) hj, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, idealDef_59, AlgHom.comp_apply,
    mapAlgHom_apply, map_C, RingHom.coe_coe, auxDef_4861, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, ideal_alg_hom_lem]
  rfl
end Main

end AuxNs827

open AuxNs827 AuxNs140 in
theorem aux_lem_5851 : auxDef_1626 := by
  intro aux_sym_5997 clear γ Φ B _ s 𝓜 I aux_sym_6193 hcomp n t hn
  obtain ⟨N, hN⟩ := aux_sym_5997 γ Φ B s 𝓜 I aux_sym_6193 hcomp
  refine ⟨n * N * t, fun p _ c hc κ l E k Q R hR hF J aux_sym_5952 => ?_⟩
  obtain ⟨ρ, hρ, h_step_45035⟩ := hN p (aux_sym_1256.aux_sym_7932 p) n (t + 1) c hn hc
  have hG := mem_of_coeff_lem_9 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((coeffDef_25 p 𝓜 κ n l E ρ R).coeff J).coeff a ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < aux_sym_8158 p a → ((coeffDef_25 p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨aux_sym_6919.2 fun b hb => ((aux_sym_6919.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left aux_sym_5952 (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', h_step_27039, h_step_34919⟩ := witt_coeff_eq_lem_32 (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at h_step_27039, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, wittRingHomAlgHomDef_3 p S s n t (c' g) =
      WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (auxDef_5165 p S s n t)) (c g) := fun g => by
    ext j
    simp only [wittRingHomAlgHomDef_3, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (aux_sym_1256.aux_sym_7932 p) S (auxDef_5165 p S s n t) _).symm
  have aux_sym_2202 := aux_lem_30006 𝓜 (wittRingHomAlgHomDef_3 p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at aux_sym_2202
  have h_step_21398 : ∀ J' : aux_sym_87 fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ aux_sym_377 p 1 J' →
      ev (aux_sym_1256.aux_sym_7932 p) _ (idealDef_65 p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [mvpoly_ideal_lem_23, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨aux_sym_2771, v', h_step_32494, hv'⟩ := h_step_45035 (auxDef_5165 p S s n t) (fun i => wittRingHomAlgHomDef_3 p S s n t (T i))
    (idealDef_65 p S s n t) (wittRingHomAlgHomDef_3 p S s n t Θ) (fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) aux_sym_2202 h_step_21398
  have aux_sym_4336 := hF (auxDef_5165 p S s n t) ((fun i => wittRingHomAlgHomDef_3 p S s n t (T i)) + idealDef_65 p S s n t) aux_sym_2771 v'
    (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b)) h_step_32494.1 h_step_32494.2.1 h_step_32494.2.2
  have hv'' : ∀ f, AuxNs4661 n (v' f) (((fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) *
      wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) (idealDef_65 p S s n t)) f) := hv'
  have hg0 : (κ.aux_sym_5421 𝓜 l E v' (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.aux_sym_5421 𝓜 l E v u).coeff 0) *
        (κ.aux_sym_5421 𝓜 l E (wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) (idealDef_65 p S s n t)) 1).coeff 0 := by
    have e : (κ.aux_sym_5421 𝓜 l E v' (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b))).coeff 0 =
        (κ.aux_sym_5421 𝓜 l E ((fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) *
          wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) (idealDef_65 p S s n t))
            (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b))).coeff 0 := by
      rw [witt_coeff_eq_of_prime_lem_7, witt_coeff_eq_of_prime_lem_7, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, aux_eq_lem_16485, eq_of_ring_hom_lem_78, WittVector.mul_coeff_zero, wittRingHomAlgHomDef_3, WittVector.map_coeff]
  have h_step_5677 : ev (aux_sym_1256.aux_sym_7932 p) _ (κ.aux_sym_8097 𝓜 v' (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b))) R =
      ev (aux_sym_1256.aux_sym_7932 p) _ (fun i => wittRingHomAlgHomDef_3 p S s n t (κ.aux_sym_8097 𝓜 v u i) *
        κ.aux_sym_8097 𝓜 (wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) (idealDef_65 p S s n t)) 1 i) R := by
    have h := aux_eq_lem_8218 (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : AuxStruct14 Φ s => n)
      (fun i => witt_eq_of_prime_lem_4 𝓜 κ n (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b))
        (fun g => AuxNs5079.witt_coeff_iff_lem_4.2 (hv'' g)) i)
    rw [h, aux_lem_718, show κ.aux_sym_8097 𝓜 (fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) (fun b => Units.map (wittRingHomAlgHomDef_3 p S s n t) (u b))
      = fun i => wittRingHomAlgHomDef_3 p S s n t (κ.aux_sym_8097 𝓜 v u i) from funext (eq_of_ring_hom_lem_64 𝓜 κ _ v u)]
    rfl
  have h_step_50876 : idealDef_59 𝓜 t κ v u (coeffDef_25 p 𝓜 κ n l E ρ R) =
      (κ.aux_sym_5421 𝓜 l E (wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) (idealDef_65 p S s n t)) 1).coeff 0 ^
          p ^ (n - 1) * ev (aux_sym_1256.aux_sym_7932 p) _ (fun i => wittRingHomAlgHomDef_3 p S s n t (κ.aux_sym_8097 𝓜 v u i) *
        κ.aux_sym_8097 𝓜 (wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) (idealDef_65 p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map (idealDef_59 (K := aux_sym_1256.aux_sym_7932 p) (n := n) 𝓜 t κ v u).toRingHom (auxDef_8061 p n ρ f)) =
        wittCoeffEvalDef ρ (fun f => wittRingHomAlgHomDef_3 p S s n t (v f)) (idealDef_65 p S s n t) :=
      funext fun f => witt_lem_21 𝓜 κ v u ρ f
    have h_step_44778 : (fun b => Units.map (WittVector.map (p := p) (idealDef_59 (K := aux_sym_1256.aux_sym_7932 p) (n := n) 𝓜 t κ v u).toRingHom :
        WittVector p (AuxStruct4 (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Φ => n) fun _ : AuxStruct14 Φ s => n) fun _ : Fin s => n) →*
          WittVector p (auxDef_5165 p S s n t))
        ((1 : Bool → (WittVector p (AuxStruct4 (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Φ => n) fun _ : AuxStruct14 Φ s => n)
          fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : idealDef_59 𝓜 t κ v u ((κ.aux_sym_5421 𝓜 l E (auxDef_8061 p n ρ) 1).coeff 0) =
        (WittVector.map (idealDef_59 (K := aux_sym_1256.aux_sym_7932 p) (n := n) 𝓜 t κ v u).toRingHom (κ.aux_sym_5421 𝓜 l E (auxDef_8061 p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [coeffDef_25, map_mul, map_pow, e1, ← eq_of_ring_hom_lem_78, hw, h_step_44778, aux_eq_lem_16167]
    congr 1
    refine DFunLike.congr_fun (aux_eq_lem_8218 (K := aux_sym_1256.aux_sym_7932 p) (dep := fun _ : AuxStruct14 Φ s => n) fun i => ?_) R
    simp only [aux_sym_3628.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [witt_eq_lem_13, ← eq_of_ring_hom_lem_64 𝓜 κ (WittVector.map (p := p)
      (idealDef_59 (K := aux_sym_1256.aux_sym_7932 p) (n := n) 𝓜 t κ v u).toRingHom) (auxDef_8061 p n ρ) 1 i, hw, h_step_44778]
  have hL : ev (aux_sym_1256.aux_sym_7932 p) _ ((fun i => wittRingHomAlgHomDef_3 p S s n t (T i)) + idealDef_65 p S s n t) Q =
      Ideal.Quotient.mk _ (ev (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_3628.map C T + aux_sym_3790 p _ S) Q) := by
    have e : (fun i => wittRingHomAlgHomDef_3 p S s n t (T i)) + idealDef_65 p S s n t =
        aux_sym_3628.map (Ideal.Quotient.mkₐ (aux_sym_1256.aux_sym_7932 p) (idealDef_51 p S s n t) :
          (AuxStruct4 S fun _ : Fin s => n) →+* auxDef_5165 p S s n t)
          (aux_sym_3628.map C T + aux_sym_3790 p _ S) := by
      rw [aux_sym_3628.eq_of_ring_hom_lem_9]
      congr 1
    rw [e, ← aux_eq_lem_16167, Ideal.Quotient.mkₐ_eq_mk]
  have h_step_3617 : (ev (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_3628.map C T + aux_sym_3790 p _ S) Q).coeff J = ev (aux_sym_1256.aux_sym_7932 p) _ T (D p _ J Q) := by
    classical
    rw [aux_decl_174 (aux_sym_3628.map C T) (aux_sym_3790 p _ S) Q (s := insert J (aux_sym_1175 p _ (aux_sym_1256.aux_sym_7932 p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [mvpoly_alg_hom_eq_lem_47, map_monomial, map_one, ring_hom_eq_lem_88, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
    · intro I _ hI
      rw [mvpoly_alg_hom_eq_lem_47, map_monomial, map_one, ring_hom_eq_lem_88, coeff_C_mul, coeff_monomial, if_neg hI, mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have aux_sym_1068 : Ideal.Quotient.mk (idealDef_51 p S s n t) (ev (aux_sym_1256.aux_sym_7932 p) _ (aux_sym_3628.map C T + aux_sym_3790 p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.aux_sym_5421 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (auxDef_4861 (K := aux_sym_1256.aux_sym_7932 p) 𝓜 n κ v u :
          (AuxStruct4 (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Φ => n) fun _ : AuxStruct14 Φ s => n) →+* S) (coeffDef_25 p 𝓜 κ n l E ρ R)) := by
    rw [← hL, aux_sym_4336, hg0, h_step_5677, map_mul, ideal_alg_hom_lem, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← h_step_50876]
    rfl
  have hcoeff : ev (aux_sym_1256.aux_sym_7932 p) _ T (D p _ J Q) = (κ.aux_sym_5421 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (aux_sym_1256.aux_sym_7932 p) _ v) (fun x => (κ.aux_sym_8097 𝓜 v u x.1.1).coeff x.1.2)
        ((coeffDef_25 p 𝓜 κ n l E ρ R).coeff J) := by
    have := coeff_eq_of_ideal_lem_2 aux_sym_1068 aux_sym_5952
    rw [h_step_3617, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (aux_sym_6193 (WittVector p S) c' T Θ v (of_mvpoly_ideal_lem_42 _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have aux_sym_5406 : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv, one_pow]
  rw [hcoeff, h_step_34919 S v u, aux_eq_lem_1183, WittVector.mul_coeff_zero, aux_sym_5406]
  linear_combination (-((κ.aux_sym_5421 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) * aevalTower (ev (aux_sym_1256.aux_sym_7932 p) _ v)
    (fun x => (κ.aux_sym_8097 𝓜 v u x.1.1).coeff x.1.2) ((coeffDef_25 p 𝓜 κ n l E ρ R).coeff J))) * hab

end aux_sym_5167.V.AuxNs272
