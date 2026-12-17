import Proofs.WittVector.WittNumberFieldPlaceDefs4
import Proofs.WittVector.WittMvpolyPoly54

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_9190.AuxNs272
  aux_sym_9190.AuxNs272.AuxNs827 aux_sym_9190.AuxNs272.AuxNs140
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace WittMvpolyNs17

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : AuxNs471 Φ η ψ ζ)

theorem eq_of_ring_hom_lem_325 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R)
    (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    prodDef_66 (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (prodDef_66 v u μ) := by
  simp only [prodDef_66, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

theorem aux_eq_lem_13459 {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    prodDef_66 (v * w) u μ = prodDef_66 v u μ * prodDef_66 w 1 μ := by
  simp only [prodDef_66, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
      mul_one]
  ring

theorem of_ring_hom_lem_57 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.auxDef_10592 b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f =
        φ (𝒞.auxDef_10592 b D v u f) := by
  simp only [AuxNs471.auxDef_10592, AuxNs471.aux_sym_5421, eq_of_ring_hom_lem_325, map_mul, map_pow]

theorem aux_eq_lem_16638 {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.auxDef_10592 b D (v * w) u f = 𝒞.auxDef_10592 b D v u f * 𝒞.auxDef_10592 b D w 1 f := by
  simp only [AuxNs471.auxDef_10592, AuxNs471.aux_sym_5421, aux_eq_lem_13459, Pi.mul_apply]
  ring

theorem aux_eq_lem_701 {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ) :
    𝒞.auxDef_10592 b (D + D') v u f = 𝒞.auxDef_10592 b D v u f * v f.2 ^ D' := by
  simp only [AuxNs471.auxDef_10592, pow_add]
  ring

theorem of_ring_hom_option_lem {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.optionDef_88 inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.optionDef_88 inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [AuxNs471.optionDef_88, Sum.elim_inl, AuxNs471.aux_sym_201]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, eq_of_ring_hom_lem_325]
  · simp [AuxNs471.optionDef_88]
  · simp [AuxNs471.optionDef_88]

theorem eq_of_option_lem_71 {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ)
    (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.optionDef_88 inv (v * w) u f i = 𝒞.optionDef_88 inv v u f i * 𝒞.optionDef_88 inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [AuxNs471.optionDef_88, Sum.elim_inl, AuxNs471.aux_sym_201]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, aux_eq_lem_13459]
  · simp only [AuxNs471.optionDef_88, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [AuxNs471.optionDef_88, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring

theorem of_witt_prime_lem_3 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : aux_sym_6310.aux_sym_6440 S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, aux_sym_6310.aux_sym_3264 Ψ 0 m (w g)) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    aux_sym_6310.aux_sym_3264 Ψ 0 m (𝒞.optionDef_88 inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [AuxNs471.optionDef_88, Sum.elim_inl, AuxNs471.aux_sym_201]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [prodDef_66] using hw μ.1
  · simpa [AuxNs471.optionDef_88] using hw (inv f.2)
  · simpa [AuxNs471.optionDef_88] using (hw g).mul (hw (inv f.2))

theorem of_witt_prime_lem_5 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : aux_sym_6310.aux_sym_6440 S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, aux_sym_6310.aux_sym_3264 Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    aux_sym_6310.aux_sym_3264 Ψ 0 m (𝒞.auxDef_10592 b D w 1 f) := by
  simp only [AuxNs471.auxDef_10592, AuxNs471.aux_sym_5421, prodDef_66, Pi.one_apply, one_zpow, Finset.prod_const_one,
    Units.val_one, mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).aux_lem_439 (by ring)
end Classes

abbrev primeDef_109 (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  AuxStruct4 (AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n) fun _ : Fin s => n

abbrev primeDef_3 (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  AuxStruct4 (AuxStruct4 (AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

def wittMvpolyDef_3 (ι : Type) (ρ : aux_sym_3628 p Φ (primeDef_109 p Φ s n)) :
    aux_sym_3628 p Φ (primeDef_3 p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
def auxDef_2272 (ι : Type) : aux_sym_3628 p ι (primeDef_3 p Φ ι s n) :=
  aux_sym_3628.map C (aux_sym_3790 p (fun _ : ι => n) (AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n))

theorem of_coeff_lem_16 (hn : 0 < n) {N : ℝ} {ρ : aux_sym_3628 p Φ (primeDef_109 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (N * aux_sym_377 p 1 J)) (f : Φ) :
    aux_sym_6310.aux_sym_3264 (AuxNs272.AuxNs140.finsetDef_270 (K := aux_sym_7932 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n
        - 1)
        (wittMvpolyDef_3 ι ρ f) :=
  aux_sym_6310.aux_sym_3264.aux_sym_62.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact AuxNs272.AuxNs140.mvpoly_mem_of_coeff_lem (hρ f j (by omega))

theorem aux_lem_22159 (hn : 0 < n) (N : ℝ) (i : ι) :
    aux_sym_6310.aux_sym_3264 (AuxNs272.AuxNs140.finsetDef_270 (K := aux_sym_7932 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n
        - 1)
        (auxDef_2272 p Φ s n ι i) :=
  fun j hj => by
    rw [auxDef_2272, aux_sym_3628.map, WittVector.map_coeff, AuxNs5079.coeff_eq_lem_45 (by omega : j < n),
        one_mul]
    exact AuxNs272.AuxNs140.aux_mem_lem_401 _

theorem aux_mem_lem_2771 (hn : 0 < n) (N : ℝ)
    {z : aux_sym_3628 p ι (primeDef_3 p Φ ι s n)}
    (hz : ∀ i, aux_sym_6310.aux_sym_3264 (AuxNs272.AuxNs140.finsetDef_270 (K := aux_sym_7932 p) (Φ := Φ) (ι := ι) (κ := Fin s)
        p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : AuxStruct4 (aux_sym_7932 p) fun _ : ι => n} (hR : R ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 k) :
    ev (aux_sym_7932 p) _ z R ∈
      (AuxNs272.AuxNs140.finsetDef_270 (K := aux_sym_7932 p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem _ AuxNs272.AuxNs140.aux_mono_lem_148
      AuxNs272.AuxNs140.alg_hom_mem_lem_36 (fun v => (p : ℤ) ^ v.1.2) _ _ R
      (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (AuxNs272.AuxNs140.aux_iff_lem_100 p hn a k).1 (aux_sym_6919.1 hR a ha)
    change AuxNs272.AuxNs140.aux_sym_8158 p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
def auxDef_11622 : (AuxStruct4 (AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[aux_sym_7932 p] AuxStruct4 (aux_sym_7932 p) fun _ :
    Φ => n :=
  aevalTower (AlgHom.id (aux_sym_7932 p) _) X

theorem aux_eq_lem_6809 (a : aux_sym_87 fun _ : Φ => n) (r : AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n) :
    auxDef_11622 p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (aux_sym_7932 p) (AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

theorem mem_of_coeff_lem_11 (hn : 0 < n) {c : ℝ} {k : ℕ}
    (H : AuxStruct4 (AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < AuxNs272.AuxNs140.aux_sym_8158 p a → H.coeff a = 0)) :
    auxDef_11622 p Φ n H ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : aux_sym_377 p 1 a ≤ k := by
    rw [AuxNs272.AuxNs140.aux_iff_lem_100 p hn]
    by_contra h'
    exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
  have h1 : (monomial a 1 : AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 k := by
    rw [aux_sym_6919]
    intro b hb
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
    rw [hb]
    exact hk
  rw [aux_eq_lem_6809]
  exact aux_sym_3570 (hH a).1 h1

variable (p s n) in
def auxDef_8631 (ρ : aux_sym_3628 p Φ (primeDef_109 p Φ s n)) (J : aux_sym_87 fun _ : Fin s => n)
    (P : AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n) : AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n :=
  auxDef_11622 p Φ n ((ev (aux_sym_7932 p) _ (auxDef_2272 p Φ s n Φ * wittMvpolyDef_3 Φ ρ) P).coeff J)

theorem aux_mem_lem_144 (hn : 0 < n) {N : ℕ} {ρ : aux_sym_3628 p Φ (primeDef_109 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (N * aux_sym_377 p 1 J)) {t : ℕ}
    (J : aux_sym_87 fun _ : Fin s => n) (aux_sym_5952 : aux_sym_377 p 1 J ≤ t) {k : ℕ} {P : AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n}
    (hP : P ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 k) : auxDef_8631 p s n ρ J P ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1
        (((N * t : ℕ) : ℝ) + k) := by
  have hW := aux_mem_lem_2771 hn (N : ℝ)
    (fun f => ((aux_lem_22159 (s := s) hn (N : ℝ) f).mul (of_coeff_lem_16 (ι := Φ) hn hρ f)).aux_lem_439
        (by ring)) hP
  refine mem_of_coeff_lem_11 hn _ fun a => ⟨?_, (hW J a).2⟩
  exact aux_sym_6919.2 fun b hb => ((aux_sym_6919.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left aux_sym_5952 (Nat.cast_nonneg N))

variable (p s n) in
def coeffOptionDef {η ψ ζ : Type} [Fintype η] (𝒞 : AuxNs471 Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : aux_sym_3628 p Φ (primeDef_109 p Φ s n)) (f : ψ × Φ)
    (R : AuxStruct4 (aux_sym_7932 p) fun _ : ζ ⊕ Option Φ => n) :
    primeDef_3 p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.auxDef_10592 b E (wittMvpolyDef_3 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (aux_sym_7932 p) _ (auxDef_2272 p Φ s n (ζ ⊕ Option Φ) * 𝒞.optionDef_88 inv
        (wittMvpolyDef_3 (ζ ⊕ Option Φ) ρ) 1 f) R

theorem option_mem_of_coeff_lem (hn : 0 < n) {N : ℝ} {ρ : aux_sym_3628 p Φ (primeDef_109 p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (N * aux_sym_377 p 1 J))
    {η ψ ζ : Type}
    [Fintype η] (𝒞 : AuxNs471 Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : AuxStruct4 (aux_sym_7932 p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 k) :
    coeffOptionDef p s n 𝒞 inv b E ρ f R ∈
      (AuxNs272.AuxNs140.finsetDef_270 (K := aux_sym_7932 p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n
          N).F
          ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := AuxNs272.AuxNs140.finsetDef_270 (K := aux_sym_7932 p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p
      n N
  have hw : ∀ g, aux_sym_6310.aux_sym_3264 Ψ 0 (n - 1) (wittMvpolyDef_3 (ζ ⊕ Option Φ) ρ g) := of_coeff_lem_16 hn hρ
  have h_step_36098 : (𝒞.auxDef_10592 b E (wittMvpolyDef_3 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    AuxNs272.AuxNs140.aux_mem_lem_2316 Ψ
        (by simpa using of_witt_prime_lem_5 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have aux_sym_398 := aux_mem_lem_2771 hn N (z := auxDef_2272 p Φ s n (ζ ⊕ Option Φ) *
    𝒞.optionDef_88 inv (wittMvpolyDef_3 (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((aux_lem_22159 hn N i).mul (of_witt_prime_lem_3 𝒞 inv hw f i)).aux_lem_439 (by ring)) hR
  unfold coeffOptionDef
  simpa only [zero_add] using Ψ.mul h_step_36098 aux_sym_398
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S]

variable (n) in
def algHomCoeffDef_4 (v : aux_sym_3628 p Φ S) (y : aux_sym_3628 p ι S) :
    (AuxStruct4 (AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n) fun _ : ι => n) →ₐ[aux_sym_7932 p] S :=
  aevalTower (ev (aux_sym_7932 p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
def idealAlgHomDef_10 (v : aux_sym_3628 p Φ S) (y : aux_sym_3628 p ι S) :
    (primeDef_3 p Φ ι s n) →ₐ[aux_sym_7932 p] AuxNs272.AuxNs827.auxDef_5165 p S s n t :=
  (Ideal.Quotient.mkₐ (aux_sym_7932 p) _).comp (mapAlgHom (algHomCoeffDef_4 n v y))

theorem mvpoly_ideal_eq_lem_21 (v : aux_sym_3628 p Φ S) (y : aux_sym_3628 p ι S)
    (P : primeDef_3 p Φ ι s n) :
    idealAlgHomDef_10 s t v y P = Ideal.Quotient.mk (AuxNs272.AuxNs827.idealDef_51 p S s n t)
      (MvPolynomial.map (algHomCoeffDef_4 n v y : (AuxStruct4 (AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n) fun _ : ι => n) →+* S)
          P) := rfl

theorem witt_mvpoly_lem_17 (v : aux_sym_3628 p Φ S) (y : aux_sym_3628 p ι S) (P : primeDef_109 p Φ s n) :
    idealAlgHomDef_10 s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (aux_sym_7932 p) _
          fun f => WittVector.map (algebraMap S (AuxNs272.AuxNs827.auxDef_5165 p S s n t))
          (v f)).toRingHom
        (fun x : aux_sym_384 (fun _ : Fin s => n) =>
            (AuxNs272.AuxNs827.idealDef_65 p S s n t x.1.1).coeff x.1.2) P := by
  have h : (idealAlgHomDef_10 (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (aux_sym_7932 p) _
          fun f => WittVector.map (algebraMap S (AuxNs272.AuxNs827.auxDef_5165 p S s n t))
          (v f)).toRingHom
        (fun x : aux_sym_384 (fun _ : Fin s => n) =>
            (AuxNs272.AuxNs827.idealDef_65 p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [idealAlgHomDef_10, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, algHomCoeffDef_4,
        aevalTower_C, Ideal.Quotient.mkₐ_eq_mk, AuxNs272.AuxNs827.ideal_alg_hom_lem]
      exact (aux_eq_lem_16167 (IsScalarTower.toAlgHom (aux_sym_7932 p) S (AuxNs272.AuxNs827.auxDef_5165 p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
      rw [idealAlgHomDef_10, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk,
        AuxNs272.AuxNs827.idealDef_65, aux_sym_3628.map, WittVector.map_coeff, AuxNs5079.coeff_lem_88]
  exact DFunLike.congr_fun h P

theorem witt_lem_58 (v : aux_sym_3628 p Φ S) (y : aux_sym_3628 p ι S)
    (ρ : aux_sym_3628 p Φ (primeDef_109 p Φ s n)) (f : Φ) :
    WittVector.map (idealAlgHomDef_10 s t v y).toRingHom (wittMvpolyDef_3 ι ρ f) =
      AuxNs272.AuxNs827.wittCoeffEvalDef ρ
          (fun g => AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (v g))
              (AuxNs272.AuxNs827.idealDef_65 p S s n t) f := by
  rw [wittMvpolyDef_3, map_add, map_one, AuxNs272.AuxNs827.wittCoeffEvalDef]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact witt_mvpoly_lem_17 v y _

theorem witt_lem_40 (v : aux_sym_3628 p Φ S) (y : aux_sym_3628 p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (idealAlgHomDef_10 s t v y).toRingHom
      (auxDef_2272 p Φ s n ι i)) = WittVector.truncate n (AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (y
          i)) := by
  refine AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => ?_
  rw [WittVector.map_coeff, AuxNs272.AuxNs827.wittRingHomAlgHomDef_3, WittVector.map_coeff, auxDef_2272, aux_sym_3628.map,
    WittVector.map_coeff, AuxNs5079.coeff_eq_lem_45 (dep := fun _ : ι => n) hj,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, idealAlgHomDef_10, AlgHom.comp_apply, mapAlgHom_apply,
    map_C, RingHom.coe_coe, algHomCoeffDef_4, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk,
        AuxNs272.AuxNs827.ideal_alg_hom_lem]
  rfl

theorem aux_eq_lem_4850 {ρ : aux_sym_3628 p Φ (primeDef_109 p Φ s n)} (v : aux_sym_3628 p Φ S)
    {v' : aux_sym_3628 p Φ (AuxNs272.AuxNs827.auxDef_5165 p S s n t)}
    (hv' : ∀ g, aux_sym_8528.wittCoeffDef_15 n (v' g) (AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (v g) *
      AuxNs272.AuxNs827.wittCoeffEvalDef ρ
          (fun g => AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (v g))
              (AuxNs272.AuxNs827.idealDef_65 p S s n t) g))
    (P : AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n) :
    ev (aux_sym_7932 p) _ v' P = idealAlgHomDef_10 s t v v
        (ev (aux_sym_7932 p) _ (auxDef_2272 p Φ s n Φ * wittMvpolyDef_3 Φ ρ) P) := by
  rw [aux_eq_lem_16167]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun g => ?_) P
  rw [AuxNs5079.witt_coeff_iff_lem_4.2 (hv' g)]
  simp only [aux_sym_3628.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [witt_lem_40, witt_lem_58]

theorem aux_eq_lem_5167 (v : aux_sym_3628 p Φ S)
    (H : AuxStruct4 (AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n) fun _ : Φ => n) :
    algHomCoeffDef_4 n v v H = ev (aux_sym_7932 p) _ v (auxDef_11622 p Φ n H) := by
  have h : algHomCoeffDef_4 n v v = (ev (aux_sym_7932 p) _ v).comp (auxDef_11622 p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, algHomCoeffDef_4, auxDef_11622, aevalTower_C,
          AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, algHomCoeffDef_4, auxDef_11622, aevalTower_X, aux_lem_23598]
  exact DFunLike.congr_fun h H

theorem witt_alg_hom_of_option_lem (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : AuxNs471 Φ η ψ ζ)
    (inv : Φ → Φ)
    (b E : ℕ) {ρ : aux_sym_3628 p Φ (primeDef_109 p Φ s n)} (v : aux_sym_3628 p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : aux_sym_3628 p Φ (AuxNs272.AuxNs827.auxDef_5165 p S s n t)}
    (hv' : ∀ g, aux_sym_8528.wittCoeffDef_15 n (v' g) (AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (v g) *
      AuxNs272.AuxNs827.wittCoeffEvalDef ρ
          (fun g => AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (v g))
              (AuxNs272.AuxNs827.idealDef_65 p S s n t) g))
    (f : ψ × Φ) (R : AuxStruct4 (aux_sym_7932 p) fun _ : ζ ⊕ Option Φ => n) :
    aux_sym_530 (𝒞.auxDef_10592 b E v'
        (fun j => Units.map (AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t :
          WittVector p S →* WittVector p (AuxNs272.AuxNs827.auxDef_5165 p S s n t)) (u j)) f) R
        (𝒞.optionDef_88 inv v'
          (fun j => Units.map (AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t :
            WittVector p S →* WittVector p (AuxNs272.AuxNs827.auxDef_5165 p S s n t)) (u j)) f) =
      algebraMap S (AuxNs272.AuxNs827.auxDef_5165 p S s n t) ((𝒞.auxDef_10592 b E v u f).coeff 0 ^ p ^ (n
          - 1)) *
        idealAlgHomDef_10 s t v (𝒞.optionDef_88 inv v u f) (coeffOptionDef p s n 𝒞 inv b E ρ f R) := by
  set Ψ := idealAlgHomDef_10 s t v (𝒞.optionDef_88 inv v u f) with hΨ
  set w := AuxNs272.AuxNs827.wittCoeffEvalDef ρ
      (fun g => AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (v g))
          (AuxNs272.AuxNs827.idealDef_65 p S s n t) with h_step_21501
  set u' := fun j =>
    Units.map (AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t : WittVector p S →* WittVector p
        (AuxNs272.AuxNs827.auxDef_5165 p S s n t))
        (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (wittMvpolyDef_3 (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => witt_lem_58 v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (primeDef_3 p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (AuxNs272.AuxNs827.auxDef_5165 p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.auxDef_10592 b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.auxDef_10592 b E v u f).coeff 0) *
        Ψ ((𝒞.auxDef_10592 b E (wittMvpolyDef_3 (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.auxDef_10592 b E v' u' f).coeff 0 =
        (𝒞.auxDef_10592 b E
            ((fun g => AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← of_ring_hom_lem_57, ← of_ring_hom_lem_57]
      refine congrArg (fun x => 𝒞.auxDef_10592 b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, aux_eq_lem_16638, WittVector.mul_coeff_zero, hu', of_ring_hom_lem_57, AuxNs272.AuxNs827.wittRingHomAlgHomDef_3,
        WittVector.map_coeff,
      ← hw, ← h1, of_ring_hom_lem_57, WittVector.map_coeff]
    rfl
  have he : ev (aux_sym_7932 p) _ (𝒞.optionDef_88 inv v' u' f) R =
      Ψ (ev (aux_sym_7932 p) _ (auxDef_2272 p Φ s n (ζ ⊕ Option Φ) * 𝒞.optionDef_88 inv
          (wittMvpolyDef_3 (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [aux_eq_lem_16167]
    refine DFunLike.congr_fun (aux_eq_lem_8218 fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.optionDef_88 inv v' u' f i) =
        WittVector.truncate n (𝒞.optionDef_88 inv
            ((fun g => AuxNs272.AuxNs827.wittRingHomAlgHomDef_3 p S s n t (v g)) * w) u' f i) := by
      rw [← of_ring_hom_option_lem, ← of_ring_hom_option_lem]
      refine congrArg (fun x => 𝒞.optionDef_88 inv x _ f i) (funext fun g => ?_)
      exact AuxNs5079.witt_coeff_iff_lem_4.2 (hv' g)
    rw [e1, eq_of_option_lem_71, map_mul, hu', of_ring_hom_option_lem]
    simp only [aux_sym_3628.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [witt_lem_40]
    congr 1
    all_goals first | rfl | rw [of_ring_hom_option_lem] | rw [← hw, ← h1, of_ring_hom_option_lem]
  rw [aux_sym_530, hg, he, coeffOptionDef, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc

section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}

variable (p n) in
def algHomOptionDef_4 (ζ : Type) : AuxStruct4 (aux_sym_7932 p) (fun _ : Option Φ => n) →ₐ[aux_sym_7932 p] AuxStruct4 (aux_sym_7932 p) fun _ :
    ζ ⊕ Option Φ => n :=
  ev (aux_sym_7932 p) _ fun o => aux_sym_3790 p (fun _ : ζ ⊕ Option Φ => n) (aux_sym_7932 p) (Sum.inr o)

theorem eq_of_option_lem_52 {ζ S : Type} [CommRing S] [Algebra (aux_sym_7932 p) S] (z : aux_sym_3628 p (ζ ⊕ Option Φ) S)
    (X : AuxStruct4 (aux_sym_7932 p) fun _ : Option Φ => n) :
    ev (aux_sym_7932 p) _ z (algHomOptionDef_4 p n ζ X) = ev (aux_sym_7932 p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (aux_sym_7932 p) _ z).comp (algHomOptionDef_4 p n ζ) = ev (aux_sym_7932 p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, algHomOptionDef_4, aux_lem_23598]
    rw [AuxNs5079.coeff_eq_lem_45 (dep := fun _ : ζ ⊕ Option Φ => n)
        (l := Sum.inr v.1.1) v.2, aux_lem_23598]
    rfl
  exact DFunLike.congr_fun h X

theorem mem_of_option_lem {ζ : Type} (hn : 0 < n) {X : AuxStruct4 (aux_sym_7932 p) fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 c) : algHomOptionDef_4 p n ζ X ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 c := by
  have h : aeval (fun v : aux_sym_384 (fun _ : Option Φ => n) =>
      (aux_sym_3790 p (fun _ : ζ ⊕ Option Φ => n) (aux_sym_7932 p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (aux_sym_6310.mvpolyFinsetFinsuppDef_3 (aux_sym_7932 p) fun v : aux_sym_384 (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c *
          (p : ℝ) ^ (n - 1)⌋ := by
    refine aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem _ (aux_sym_6310.aux_mono_lem_153 _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact aux_sym_6310.aux_mem_lem_2219 _ a)
      (fun v : aux_sym_384 (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [AuxNs5079.coeff_eq_lem_45 v.2]
      exact aux_sym_6310.aux_mem_lem_2527 _ _
    · exact Int.le_floor.2
        (by exact_mod_cast (AuxNs272.AuxNs140.aux_iff_lem_100 p hn a c).1 (aux_sym_6919.1 hX a ha))
  have e : algHomOptionDef_4 p n ζ X = aeval (fun v : aux_sym_384 (fun _ : Option Φ => n) =>
      (aux_sym_3790 p (fun _ : ζ ⊕ Option Φ => n) (aux_sym_7932 p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, aux_sym_6919]
  intro b hb
  rw [AuxNs272.AuxNs140.aux_iff_lem_100 p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

theorem witt_coeff_eq_lem_24 [Finite Φ] (clear : AuxNs6637.wittPrimeCoeffDef_10) (hn : 0 < n)
    {η ψ ζ : Type}
    [Fintype η]
    (𝒞 : AuxNs471 Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : AuxStruct4 (AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < AuxNs272.AuxNs140.aux_sym_8158 p a → H.coeff a = 0)) :
    ∃ R' : AuxStruct4 (aux_sym_7932 p) (fun _ : ζ ⊕ Option Φ => n), R' ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (aux_sym_7932 p) S] (v : aux_sym_3628 p Φ S) (u : η → (WittVector p S)ˣ),
        ev (aux_sym_7932 p) _ (𝒞.optionDef_88 inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          algHomCoeffDef_4 n v (𝒞.optionDef_88 inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n) (hh : h ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 c) =>
      clear p (aux_sym_7932 p) Φ n c h hn hh
  choose aux_sym_491 h_step_51560 h_step_18203 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * algHomOptionDef_4 p n ζ (aux_sym_491 (H.coeff a) (hH a).1),
      sum_mem fun a ha => ?_, ?_⟩
  · have hk : aux_sym_377 p 1 a ≤ k := by
      rw [AuxNs272.AuxNs140.aux_iff_lem_100 p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : AuxStruct4 (aux_sym_7932 p) fun _ : ζ ⊕ Option Φ => n) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 k := by
      rw [aux_sym_6919]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := mem_of_option_lem (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (aux_sym_6919.2 fun b hb => le_of_eq (aux_iff_lem_956.1 (h_step_51560 (H.coeff a) (hH a).1) b hb))
    simpa using aux_sym_3570 h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : aux_sym_87 fun _ : ζ ⊕ Option Φ => n) (r : AuxStruct4 (aux_sym_7932 p) fun _ : Φ => n),
        algHomCoeffDef_4 n v (𝒞.optionDef_88 inv v u f) (monomial a r) =
          ev (aux_sym_7932 p) _ v r * ev (aux_sym_7932 p) _ (𝒞.optionDef_88 inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (aux_sym_7932 p) (fun _ : Φ => n) v).toRingHom
          (fun x : aux_sym_384 (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.optionDef_88 inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.optionDef_88 inv v u f (Sum.inr o)) = fun o =>
        o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, eq_of_option_lem_52, e, h_step_18203 _ _ S (v (inv f.2)) v, hm]
    ring
end Clear

end WittMvpolyNs17

end aux_sym_4781.aux_sym_9190.AuxNs896
