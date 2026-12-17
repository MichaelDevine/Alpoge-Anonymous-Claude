import Proofs.WittVector.WittMvpolyMatrix66
import Proofs.WittVector.WittMvpolySubmoduleEq47
import Proofs.WittVector.WittRingHomPrimeEq2
import Proofs.WittVector.WittMvpolyRingHom7
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable {p : ℕ} [Fact p.Prime]
section aux_sym_2811
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
theorem sum_eq_lem_382 (ω : ι → ℝ) (a : aux_sym_87 dep) :
    aux_sym_377 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * aux_sym_3308 p v) := by
  rw [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [nsmul_eq_mul]

theorem aux_mem_lem_2678 (ω : ι → ℝ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0

theorem aux_mem_lem_1927 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω
    γ) :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans hγ

theorem sum_prod_mem_of_finset_lem_13 (ω : ι → ℝ) {σ : Type} (s : Finset σ) (f : σ → AuxStruct4 K dep) (e : σ →
    ℕ) (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ submoduleDef_45 p dep K ω (β v)) : ∏ v ∈ s, f v ^ e v ∈ submoduleDef_45 p dep K ω (∑ v ∈ s, e v *
        β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2678 (p := p) (K := K) (dep := dep) ω
  | insert v s aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact aux_sym_3570 (aux_mem_lem_1507 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem mem_of_coeff_lem_3 {ι' : Type} {h_step_5712 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ) (z : aux_sym_3628 p ι (AuxStruct4 K
    h_step_5712))
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ submoduleDef_45 p h_step_5712 K ω (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^
        (dep l))))
    {Q : AuxStruct4 K dep} {γ : ℝ} (hQ : Q ∈ submoduleDef_45 p dep K W γ) : ev K dep z Q ∈ submoduleDef_45 p h_step_5712 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (aux_mem_lem_1927 ?_ (sum_prod_mem_of_finset_lem_13 ω a.support _ a
    (fun v => W v.1.1 * aux_sym_3308 p v) fun v _ => hz v.1.1 v.1.2 v.2))
  rw [← sum_eq_lem_382]
  exact aux_sym_6919.1 hQ a ha

theorem mem_of_coeff_lem_12 {ι' : Type} {h_step_5712 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ) (S : Set ι)
    (z : aux_sym_3628 p ι (AuxStruct4 K h_step_5712))
    (hz : ∀ l ∈ S, ∀ j < dep l, (z l).coeff j ∈ submoduleDef_45 p h_step_5712 K ω (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ)
        ^ (dep l))))
    {Q : AuxStruct4 K dep} {γ : ℝ} (hQ : Q ∈ submoduleDef_45 p dep K W γ) (hS : ∀ a ∈ Q.support, ∀ v ∈ a.support, v.1.1
        ∈ S) :
    ev K dep z Q ∈ submoduleDef_45 p h_step_5712 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (aux_mem_lem_1927 ?_ (sum_prod_mem_of_finset_lem_13 ω a.support _ a
    (fun v => W v.1.1 * aux_sym_3308 p v) fun v aux_sym_6589 => hz v.1.1 (hS a ha v aux_sym_6589) v.1.2 v.2))
  rw [← sum_eq_lem_382]
  exact aux_sym_6919.1 hQ a ha

omit [Fact p.Prime] in
theorem aux_eq_lem_15272 (ω : ι → ℝ) (W : ℝ) (a : aux_sym_87 dep)
    (h : ∀ v ∈ a.support, ω v.1.1 = W) :
    aux_sym_377 p ω a = W * aux_sym_377 p 1 a := by
  rw [sum_eq_lem_382, sum_eq_lem_382, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v aux_sym_6589 => by rw [h v aux_sym_6589, Pi.one_apply]; ring

theorem aux_mem_lem_2085 {ω : ι → ℝ} {γ : ℝ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_85 p dep K ω
    γ) : Q ∈ submoduleDef_45 p dep K ω γ :=
  aux_sym_6919.2 fun a ha => (aux_iff_lem_956.1 hQ a ha).le

end aux_sym_2811

section aux_sym_9480
variable (N q d t u : ℕ)

theorem aux_eq_lem_524 : aux_sym_9509 N q d t * aux_decl_672 N q d t = d * ((aux_sym_10064 N q t + 1) * aux_decl_663 N q d t + aux_decl_672 N q d
    t) := by
  unfold aux_sym_9509 aux_decl_663; ring

theorem aux_le_lem_8915 {d : ℕ} (hd : 1 ≤ d) : 1 ≤ aux_sym_9509 N q d t := by
  unfold aux_sym_9509
  simpa using Nat.mul_le_mul hd (Nat.le_add_left 1 ((aux_sym_10064 N q t + 1) * N * (aux_sym_9521 N q t + aux_decl_901 N q)))

theorem aux_le_lem_2141 : 4 + 4 * d * N ≤ aux_decl_672 N q d t := by
  have hs : 1 ≤ aux_sym_9521 N q t + aux_decl_901 N q := by unfold aux_decl_901; omega
  have hN : N ≤ N ^ 2 * (aux_sym_9521 N q t + aux_decl_901 N q) :=
    calc N ≤ N * N := Nat.le_mul_self N
      _ = N ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * (aux_sym_9521 N q t + aux_decl_901 N q) := Nat.mul_le_mul_left _ hs
  have h2 := Nat.mul_le_mul_left d hN
  unfold aux_decl_672 aux_sym_5748
  nlinarith [Nat.zero_le ((4 * aux_sym_10064 N q t + 4) * (aux_sym_10064 N q t + 1) * (aux_decl_916 N t + 1))]

theorem aux_le_lem_1193 : aux_decl_672 N q d t * (aux_sym_9509 N q d t + 1) + aux_decl_663 N q d t + 1 ≤ auxDef_13912 N q d t := by
  unfold auxDef_13912
  set S := aux_decl_672 N q d t * (aux_sym_9509 N q d t + 1) + aux_decl_663 N q d t + aux_decl_847 N q t + aux_decl_917 N q t + 4
  calc aux_decl_672 N q d t * (aux_sym_9509 N q d t + 1) + aux_decl_663 N q d t + 1 ≤ S := by omega
    _ ≤ S ^ 4 := Nat.le_self_pow (by norm_num) S

theorem aux_le_lem_5751 : (aux_sym_10064 N q t + 1) * aux_decl_663 N q d t ≤ aux_decl_965 N q d t u := by
  have key : ∀ S : ℕ, aux_sym_10064 N q t + 1 ≤ S → aux_decl_663 N q d t ≤ S → (aux_sym_10064 N q t +
      1) * aux_decl_663 N q d t ≤ S ^ 8 :=
    fun S h1 h2 => calc (aux_sym_10064 N q t + 1) * aux_decl_663 N q d t ≤ S * S := Nat.mul_le_mul h1 h2
      _ = S ^ 2 := (sq S).symm
      _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold aux_decl_965
  exact key _ (by omega) (by omega)

theorem aux_le_lem_1130 : 1 ≤ aux_decl_965 N q d t u := by
  unfold aux_decl_965
  exact Nat.one_le_pow _ _ (by omega)

theorem aux_eq_lem_5210 {d : ℕ} (hd : 1 ≤ d) (h' : ℝ) :
    aux_sym_3734 N q d t u h' 0 / d = (2 * aux_sym_5748 N q d t * aux_sym_9509 N q d t + aux_sym_5748 N q d t + 1) * aux_decl_672 N q d t := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [aux_sym_3734]
  field_simp
end aux_sym_9480

section h_step_35708
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem le_of_submodule_lem_35 {M M' M'' : Submodule K (AuxStruct4 K dep)} (h : M' ≤
    M'') : M * M' ≤ M * M'' :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul hm (h hn)

theorem mem_of_submodule_lem_28 {M : Submodule K (AuxStruct4 K dep)} {x y : ℝ} {F G : AuxStruct4 K dep} (hF : F ∈ M *
    submoduleDef_45 p dep K 1 x)
    (hG : G ∈ submoduleDef_45 p dep K 1 y) : G * F ∈ M * submoduleDef_45 p dep K 1 (x + y) := by
  refine Submodule.mul_induction_on hF (fun m hm r hr => ?_) (fun a b ha hb => ?_)
  · rw [show G * (m * r) = m * (r * G) by ring]
    exact Submodule.mul_mem_mul hm (aux_sym_3570 hr hG)
  · rw [mul_add]; exact add_mem ha hb

theorem mem_of_submodule_lem_27 {M : Submodule K (AuxStruct4 K dep)} {x y : ℝ} (hxy : x ≤ y) {F : AuxStruct4 K dep}
    (hF : F ∈ M * submoduleDef_45 p dep K 1 x) : F ∈ M * submoduleDef_45 p dep K 1 y :=
  le_of_submodule_lem_35 (fun _ h => aux_mem_lem_1927 hxy h) hF

theorem mem_of_submodule_lem_124 {M : Submodule K (AuxStruct4 K dep)} {x y F : AuxStruct4 K dep} {c c' : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ submoduleDef_45 p dep K 1 c) (hy : y ∈ submoduleDef_45 p dep K 1 c) (hF : F ∈ submoduleDef_45 p dep K 1 c') (h : x - y ∈
        M) (T : ℕ) :
    (x ^ T - y ^ T) * F ∈ M * submoduleDef_45 p dep K 1 ((T - 1 : ℝ) * c + c') := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [← geom_sum₂_mul, mul_comm _ (x - y), mul_assoc]
  refine Submodule.mul_mem_mul h (aux_sym_3570 (Submodule.sum_mem _ fun a ha => ?_) hF)
  have ha := Finset.mem_range.1 ha
  refine aux_mem_lem_1927 ?_ (aux_sym_3570 (aux_mem_lem_1507 hx a) (aux_mem_lem_1507 hy (T - 1 - a)))
  have : ((a : ℕ) : ℝ) + ((T - 1 - a : ℕ) : ℝ) = (T - 1 : ℝ) := by
    rw [← Nat.cast_add, show a + (T - 1 - a) = T - 1 by omega, Nat.cast_sub (by omega),
        Nat.cast_one]
  nlinarith
end h_step_35708

section objects
variable (p) (N q d t : ℕ)

abbrev auxDef_3329 : Type := AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1

abbrev auxDef_13625 : Type := AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_11688 N q d (aux_decl_916 N
    t) × Fin d => aux_sym_10064 N q t + 1

def auxDef_8644 (l : AuxNs4022 N q d (aux_decl_916 N t) × Fin d) : aux_sym_384 fun _ : AuxNs4022 N q d (aux_decl_916 N
    t) × Fin d => aux_sym_10064 N q t + 1 :=
  ⟨(l, 0), Nat.succ_pos _⟩

def wittRingHomSumDef_4 (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_3628 p (Fin (N + 1)) (auxDef_3329 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (auxDef_3329 p N q d t))
    (aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.aux_sym_2 ρ, i)) fun k =>
      ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* auxDef_3329 p N q d t) (a b) *
        aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.n ρ k b, i)

def wittRingHomSumDef_3 (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_3628 p (Fin (N + 1)) (auxDef_13625 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (auxDef_13625 p N q d t)) 0 fun k =>
    ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* auxDef_13625 p N q d t) (-a b) *
      aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) ((.inl (ρ, k, b) : auxDef_11688 N q d (aux_decl_916 N t)), i)

variable {R : Type} [CommRing R]

def wittMatrixRingHomDef_15 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (i : Fin d) (f : Fin q) (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_10064 N q t + 1) :
    AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin (N + 1) => aux_sym_10064 N q t + 1 :=
  ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (primeDef_68 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N)
    (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1)
      (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N (auxDef_11288 p N q d σ B i f)) P)

def wittMatrixRingHomDef_10 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N)
    (Fin N) R)
    (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) : aux_sym_3628 p (Fin (N + 1)) (auxDef_3329 p N q d t) :=
  aux_sym_3628.map (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : auxDef_11688 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
    (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1))).toRingHom (wittRingHomSumDef_3 p N q d t i ρ
        a)

def auxDef_13657 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_10064
        N q t + 1) :
    auxDef_3329 p N q d t :=
  ∑ I ∈ (aux_sym_1175 p _ (aux_sym_1256.aux_sym_7932 p) (wittMatrixRingHomDef_15 p N q d t σ B i (h_step_30785 ρ) P)).support with aux_sym_377 p 1 I < 1,
    ev (aux_sym_1256.aux_sym_7932 p) _ (wittRingHomSumDef_4 p N q d t i ρ a) (D p (aux_sym_1256.aux_sym_7932 p) I (wittMatrixRingHomDef_15 p N q d t
        σ B i (h_step_30785 ρ) P)) *
      ev (aux_sym_1256.aux_sym_7932 p) _ (wittMatrixRingHomDef_10 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ a) (monomial I 1)
end objects

section chain

theorem witt_eq_of_ring_hom_lem_7 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (y :
    WittVector p S) :
    WittVector.map f (wittFinsetCoeffDef_3 p n y) = wittFinsetCoeffDef_3 p n (WittVector.map f y) := by
  simp only [wittFinsetCoeffDef_3, map_sum, map_mul, map_pow, map_neg, map_sub, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem witt_eq_lem_24 {S : Type} [CommRing S] {n k : ℕ} (hn : 0 < n) {y y' : WittVector
    p S}
    (h : WittVector.truncate n y = WittVector.truncate n y') :
    WittVector.truncate n (wittFinsetCoeffDef_3 p k y) = WittVector.truncate n (wittFinsetCoeffDef_3 p k y') := by
  have hc : y.coeff 0 = y'.coeff 0 := (AuxNs5079.witt_coeff_iff_lem_4.1 h) 0 hn
  simp only [wittFinsetCoeffDef_3, map_sum, map_mul, map_pow, map_neg, map_sub, h, hc]

theorem witt_coeff_lem_5 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S) :
    WittVector.truncate n (wittFinsetCoeffDef_3 p n y * y) = WittVector.truncate n (WittVector.teichmuller p
        (y.coeff 0 ^ n)) := by
  refine AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => ?_
  rw [mul_comm (wittFinsetCoeffDef_3 p n y) y, map_pow]
  exact aux_lem_24463 p S n y j hj

theorem witt_ring_hom_eq_lem {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ) (z :
    aux_sym_3628 p ι S)
    (l : ι) : WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : AuxStruct4 K (fun _ : ι =>
        n) →+* S)
      (aux_sym_3790 p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) :=
  witt_lem_63 (dep := fun _ : ι => n) (K := K) z l

theorem witt_ring_hom_lem_17 {K ι S : Type} [Field K] [CommRing S] [Algebra K S] {dep : ι →
    ℕ} (z : aux_sym_3628 p ι S)
    (c : WittVector p K) : WittVector.map (ev K dep z : AuxStruct4 K dep →+* S) (WittVector.map (C : K →+*
        AuxStruct4 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (ev K dep z).commutes (c.coeff j)

omit [Fact p.Prime] in
theorem coeff_lem_80 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : ι => m +
        1) := by
  simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem witt_ring_hom_of_matrix_lem {R : Type} [CommRing R] (N q d t : ℕ) (σ : Fin d → (R →+* WittVector p
    (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin
        N) (i ρ : Fin d)
    (k : Fin N) (b : Fin (N - 1)) :
    wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1) ((.inl (ρ, k, b) : auxDef_11688 N q d (aux_decl_916 N
        t)), i) =
      aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.n ρ k b, i) - aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.aux_sym_2 ρ, i) *
        ∑ j, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* auxDef_3329 p N q d t) (σ i (B (h_step_30785 ρ) k j)) *
          aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y b j, i) := by
  simp only [wittMatrixRingHomDef_12, mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, mvpolyMatrixSumDef_12, eval₂_sub, eval₂_mul, eval₂_X, eval₂_sum, eval₂_C,
      RingHom.comp_apply]

end chain

section h_step_44068
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem of_witt_matrix_lem_6 (hF : wittMatrixDetDef_2) (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin
        N) (i ρ : Fin d)
    (aux_sym_6395 : (σ i (B (h_step_30785 ρ)).det).coeff 0 ≠ 0) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin N => aux_sym_10064 N q t + 1) (W : ℕ)
    (hW : ∀ (S : Type) [CommRing S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (z : aux_sym_3628 p (Fin N) S) (x : S),
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (fun j => WittVector.teichmuller p x *
          z j) P =
        x ^ W * ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) z P) :
    X (auxDef_8644 N q d t (AuxNs4022.aux_sym_2 ρ, i)) ^ ((aux_sym_10064 N q t + 1) * W) *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i
            a) P =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin (N + 1) => aux_sym_10064 N q t + 1)
        (wittRingHomSumDef_4 p N q d t i ρ a + wittMatrixRingHomDef_10 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ a)
        (wittMatrixRingHomDef_15 p N q d t σ B i (h_step_30785 ρ) P) := by
  classical
  set z := wittRingHomSumDef_4 p N q d t i ρ a + wittMatrixRingHomDef_10 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i ρ a with hz
  set ε : WittVector p (auxDef_3329 p N q d t) := aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.aux_sym_2 ρ, i) with hε
  set x := wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i a with hx
  set aux_sym_1872 : Matrix (Fin N) (Fin N) (WittVector p (aux_sym_1256.aux_sym_7932 p)) := (B (h_step_30785 ρ)).map (σ i) with aux_sym_6184
  have hdet' : aux_sym_1872.det.coeff 0 ≠ 0 := by
    rw [aux_sym_6184, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact aux_sym_6395
  set w : aux_sym_3628 p (Fin N) (auxDef_3329 p N q d t) := fun j => wittFinsetCoeffDef_3 p (aux_sym_10064 N q t + 1) ε * ε * x j with hw
  have hε0 : ε.coeff 0 = X (auxDef_8644 N q d t (AuxNs4022.aux_sym_2 ρ, i)) := coeff_lem_80 (aux_sym_10064 N q t) _
  have h1 : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => (aux_sym_10064 N q t + 1)) w P = X (auxDef_8644 N q d t (AuxNs4022.aux_sym_2
      ρ, i)) ^ ((aux_sym_10064 N q t + 1) * W) * ev (aux_sym_1256.aux_sym_7932 p) _ x P := by
    have e1 : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => (aux_sym_10064 N q t + 1)) w =
        ev (aux_sym_1256.aux_sym_7932 p) _ (fun j => WittVector.teichmuller p (X (auxDef_8644 N q d t (AuxNs4022.aux_sym_2 ρ, i))
            ^ (aux_sym_10064 N q t + 1)) * x j) := by
      refine aux_eq_lem_8218 fun j => ?_
      show WittVector.truncate (aux_sym_10064 N q t + 1) (wittFinsetCoeffDef_3 p (aux_sym_10064 N q t + 1) ε * ε * x
          j) = WittVector.truncate (aux_sym_10064 N q t + 1) (WittVector.teichmuller p _ * x j)
      rw [map_mul, witt_coeff_lem_5, hε0, ← map_mul]
    rw [e1, pow_mul]
    exact hW _ _ _
  have h2 := hF p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N aux_sym_1872 hdet' (auxDef_3329 p N q d t) w P
  have h_step_18726 : z 0 = ε := by
    simp [hz, wittRingHomSumDef_4, wittMatrixRingHomDef_10, wittRingHomSumDef_3, aux_sym_3628.map, hε]
  have aux_sym_6646 : ∀ k : Fin N, WittVector.truncate (aux_sym_10064 N q t + 1) (z
      k.succ) = WittVector.truncate (aux_sym_10064 N q t + 1)
      (∑ b, WittVector.map (C : (aux_sym_1256.aux_sym_7932 p) →+* auxDef_3329 p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (aux_sym_1256.aux_sym_7932 p) →+* auxDef_3329 p N q d t) (σ i (B (h_step_30785 ρ) k j)) *
          aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y b j, i))) := by
    intro k
    have e2 : ∑ b, WittVector.map (C : (aux_sym_1256.aux_sym_7932 p) →+* auxDef_3329 p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (aux_sym_1256.aux_sym_7932 p) →+* auxDef_3329 p N q d t) (σ i (B (h_step_30785 ρ) k
            j)) * aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y b j, i)) =
        ∑ b, WittVector.map (C : (aux_sym_1256.aux_sym_7932 p) →+* auxDef_3329 p N q d t) (a
            b) * aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.n ρ k b, i) +
        ∑ b, WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (auxDef_3329 p N q d t)) (-a b) *
          wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1) ((.inl (ρ, k, b) : auxDef_11688 N q d
              (aux_decl_916 N t)), i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [witt_ring_hom_of_matrix_lem, map_neg, MvPolynomial.algebraMap_eq]
      ring
    rw [e2]
    simp only [hz, Pi.add_apply, wittRingHomSumDef_4, wittMatrixRingHomDef_10, wittRingHomSumDef_3, aux_sym_3628.map, Fin.cases_succ,
        map_add, map_sum,
      map_mul, AlgHom.toRingHom_eq_coe, witt_ring_hom_lem_17, witt_ring_hom_eq_lem]
  have h3 : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => (aux_sym_10064 N q t + 1)) (aux_sym_3628.map (ev (aux_sym_1256.aux_sym_7932 p)
      (fun _ : Fin (N + 1) => (aux_sym_10064 N q t + 1)) z : (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin (N + 1) => aux_sym_10064
          N q t + 1) →+* auxDef_3329 p N q d t)
      (primeDef_68 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N)) =
      ev (aux_sym_1256.aux_sym_7932 p) _ (fun k => ∑ j, WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (auxDef_3329 p N
          q d t)) (aux_sym_1872 k j) * w j) := by
    refine aux_eq_lem_8218 fun k => ?_
    show WittVector.truncate (aux_sym_10064 N q t + 1) (WittVector.map (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin (N
        + 1) => (aux_sym_10064 N q t + 1)) z : (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin (N + 1) => aux_sym_10064 N q t +
            1) →+* auxDef_3329 p N q d t)
      (wittFinsetCoeffDef_3 p (aux_sym_10064 N q t + 1) (aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p) 0) * aux_sym_3790 p _ (aux_sym_1256.aux_sym_7932 p)
          k.succ)) = _
    rw [map_mul, witt_eq_of_ring_hom_lem_7, map_mul, witt_eq_lem_24 (Nat.succ_pos _)
        (witt_ring_hom_eq_lem (aux_sym_10064 N q t + 1) z 0),
      witt_ring_hom_eq_lem (aux_sym_10064 N q t + 1) z k.succ, h_step_18726, aux_sym_6646 k, ← map_mul]
    refine congrArg (WittVector.truncate (aux_sym_10064 N q t + 1)) ?_
    simp only [hw, hx, wittRingHomSumDef_5, aux_sym_6184, Matrix.map_apply, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [wittMatrixRingHomDef_15, aux_eq_lem_16167, h3, show auxDef_11288 p N q d σ B i (h_step_30785 ρ) = aux_sym_1872⁻¹ from rfl, h2, h1]
end h_step_44068

end aux_sym_4781.AuxNs4098
