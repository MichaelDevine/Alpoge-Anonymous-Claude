module
public import Proofs.WittVector.WittMvpolyMatrix47
public import Proofs.WittVector.WittMvpolyAlgHom5
public import Proofs.WittVector.WittMvpolyLinearMapEq
public import Proofs.WittVector.WittMvpolyRingHom7
public import Foundations.WittVector.WittMvpolyPoly2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

section AuxNs1889
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_eq_of_ring_hom_lem_4 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [AuxNs5079.witt_coeff_iff_lem_4] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

private theorem witt_ring_hom_eq_lem_6 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : aux_sym_3628 p ι S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : AuxStruct4 K (fun _ : ι => n) →+* S)
      (aux_sym_3790 p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((aux_sym_3790 p (fun _ : ι => n) K l).coeff j) = _
  rw [show (aux_sym_3790 p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : aux_sym_384 fun _ : ι => n) from dif_pos hj]
  exact aux_lem_23598 z _

private theorem witt_ring_hom_lem_21 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : aux_sym_3628 p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : AuxStruct4 K dep →+* S) (WittVector.map (C : K →+* AuxStruct4 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

private theorem witt_ring_hom_lem_16 {ι : Type} {dep : ι → ℕ} (Φ : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep)) (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : aux_sym_6310.aux_sym_3264 Φ 0 m (WittVector.map (C : K →+* AuxStruct4 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem witt_ring_hom_lem_24 {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (AuxStruct4 K dep))
    (hw : ∀ b, aux_sym_6310.aux_sym_3264 Φ γ m (w b)) : aux_sym_6310.aux_sym_3264 Φ γ m (∑ b, WittVector.map (C : K →+* AuxStruct4 K dep) (c b) * w b) :=
  aux_sym_6310.aux_sym_3264.aux_sym_39 fun b _ => ((witt_ring_hom_lem_16 Φ hΦ m (c b)).mul (hw b)).aux_lem_439 (zero_add γ)

private theorem witt_ring_hom_lem_12 {ι ι' : Type} {h_step_5712 : ι' → ℕ} (Φ : aux_sym_6310.aux_sym_6440 (AuxStruct4 K h_step_5712)) {γ : ℤ} {m : ℕ}
    (z : aux_sym_3628 p ι (AuxStruct4 K h_step_5712)) (l : ι) (h : aux_sym_6310.aux_sym_3264 Φ γ m (z l)) :
    aux_sym_6310.aux_sym_3264 Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : AuxStruct4 K (fun _ : ι => m + 1) →+* AuxStruct4 K h_step_5712)
      (aux_sym_3790 p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [AuxNs5079.witt_coeff_iff_lem_4.1 (witt_ring_hom_eq_lem_6 (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem finset_lem_4 (m : ℕ) (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (aux_sym_3790 p (fun _ : ι => m + 1) K l) :=
  (mem_of_finset_lem_39 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).aux_lem_439 (by simp)

private theorem finset_lem_78 (m : ℕ) (l : ι) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v : aux_sym_384 (fun _ : ι => m + 1) => -(aux_sym_6278 p (m + 1) Finset.univ v : ℤ)) (-1) m
      (aux_sym_3790 p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : aux_sym_384 fun _ : ι => m + 1) from dif_pos hj']
  have h := aux_sym_6310.aux_mem_lem_2527 (R := K) (fun v : aux_sym_384 (fun _ : ι => m + 1) => -(aux_sym_6278 p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(aux_sym_6278 (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p : ℤ) ^ j := by
    simp [aux_sym_6278]
  rwa [hw] at h

private theorem mem_of_finset_lem_59 {m : ℕ} {P : AuxStruct4 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 γ := by
  have h := AuxNs2270.aux_mem_lem_2684 (p := p) (fun _ => le_rfl) hP
  simp only [AuxNs2270.finset_eq_lem_42] at h
  exact aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hx

private theorem coeff_mem_of_witt_finset_lem_2 {m : ℕ} {z : WittVector p (AuxStruct4 K fun _ : ι => m + 1)} {c : ℕ}
    (hz : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  mem_of_finset_lem_59 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

private theorem coeff_mem_of_witt_finset_lem {m : ℕ} {z : WittVector p (AuxStruct4 K fun _ : ι => m + 1)}
    (hu : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v : aux_sym_384 (fun _ : ι => m + 1) => -(aux_sym_6278 p (m + 1) Finset.univ v : ℤ)) (-1) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ submoduleDef_85 p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := hu l (Nat.le_of_lt_succ hl)
  have h2 := hd l (Nat.le_of_lt_succ hl)
  rw [show (1 : ℤ) * (p : ℤ) ^ l = ((p ^ l : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show (-1 : ℤ) * (p : ℤ) ^ l = -((p ^ l : ℕ) : ℤ) by push_cast; ring] at h2
  have h_step_48525 := aux_sym_6310.iff_of_mvpoly_lem_13.1 h1
  have h2' := aux_sym_6310.iff_of_mvpoly_lem_40.1 h2
  refine aux_iff_lem_956.2 fun a ha => ?_
  have hw : Finsupp.weight (aux_sym_6278 p (m + 1) Finset.univ) a = p ^ l := le_antisymm (h_step_48525 a ha) (h2' a ha)
  have h3 := finsupp_eq_of_finset_lem_6 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
  simp only [AuxNs2270.finset_eq_lem_42, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

private theorem mem_of_finset_lem_105 {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : aux_sym_3628 p ι (AuxStruct4 K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : AuxStruct4 K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ submoduleDef_45 p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (auxDef_1737 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : aux_sym_384 (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine aux_sym_6310.aux_sym_6440.aeval_of_mvpoly_alg_hom_lem _ AuxNs2270.aux_mono_lem_158 (fun c' => AuxNs2270.alg_hom_mem_lem_33 c')
      (fun v : aux_sym_384 (fun _ : ι => m + 1) => (c : ℤ) * (aux_sym_6278 p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (aux_sym_6278 p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [aux_sym_6278]
      rw [hw]
      exact h
    · have h1 := finsupp_eq_of_finset_lem_6 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
      simp only [AuxNs2270.finset_eq_lem_42] at h1
      have h2 : aux_sym_377 p 1 a ≤ γ := aux_sym_6919.1 hQ a ha
      have h3 : (Finsupp.weight (aux_sym_6278 p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (aux_sym_6278 p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (aux_sym_6278 p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have aux_sym_10106 : Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => (c : ℤ) * (aux_sym_6278 p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (aux_sym_6278 p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [aux_sym_10106]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine mem_of_finset_lem_59 hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤ c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring
end AuxNs1889

section h_step_15529
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem witt_ring_hom_of_matrix_lem_8 {S : Type} [CommRing S] [Algebra K S] (m N : ℕ) (e : Fin N → ℕ)
    (aux_sym_2554 : Matrix (Fin N) (Fin N) (WittVector p K)) (z : aux_sym_3628 p (Fin (N + 1)) S) (j : Fin N) :
    WittVector.truncate (m + 1)
        (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : AuxStruct4 K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (auxDef_7157 p K m N e) :
              AuxStruct4 K (fun _ : Fin N => m + 1) →+* AuxStruct4 K (fun _ : Fin (N + 1) => m + 1))
            (wittMatrixRingHomDef_4 p K m N aux_sym_2554 j))) =
      WittVector.truncate (m + 1) (∑ k, WittVector.map (algebraMap K S) (aux_sym_2554 j k) * (z 0 ^ e k * z k.succ)) := by
  have hu : ∀ k, WittVector.truncate (m + 1)
      (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : AuxStruct4 K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (auxDef_7157 p K m N e) :
            AuxStruct4 K (fun _ : Fin N => m + 1) →+* AuxStruct4 K (fun _ : Fin (N + 1) => m + 1))
          (aux_sym_3790 p (fun _ : Fin N => m + 1) K k))) = WittVector.truncate (m + 1) (z 0 ^ e k * z k.succ) := by
    intro k
    rw [witt_eq_of_ring_hom_lem_4 _ (witt_ring_hom_eq_lem_6 (m + 1) (auxDef_7157 p K m N e) k)]
    simp only [auxDef_7157, map_mul, map_pow, witt_ring_hom_eq_lem_6]
  have hsum : WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : AuxStruct4 K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (auxDef_7157 p K m N e) :
            AuxStruct4 K (fun _ : Fin N => m + 1) →+* AuxStruct4 K (fun _ : Fin (N + 1) => m + 1))
          (wittMatrixRingHomDef_4 p K m N aux_sym_2554 j)) =
      ∑ k, WittVector.map (algebraMap K S) (aux_sym_2554 j k) *
        WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : AuxStruct4 K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (auxDef_7157 p K m N e) :
              AuxStruct4 K (fun _ : Fin N => m + 1) →+* AuxStruct4 K (fun _ : Fin (N + 1) => m + 1))
            (aux_sym_3790 p (fun _ : Fin N => m + 1) K k)) := by
    simp only [wittMatrixRingHomDef_4, map_sum, map_mul, witt_ring_hom_lem_21, MvPolynomial.algebraMap_eq]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, hu k]

variable {p}

private theorem ring_hom_finset_of_witt_lem {m N : ℕ} (r : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ r)
    (aux_sym_2554 : Matrix (Fin N) (Fin N) (WittVector p K)) (l : Fin N) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : Fin (N + 1) => m + 1) K (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (aux_sym_3628.map (ev K (fun _ : Fin N => m + 1) (auxDef_7157 p K m N e) :
          AuxStruct4 K (fun _ : Fin N => m + 1) →+* AuxStruct4 K (fun _ : Fin (N + 1) => m + 1)) (wittMatrixRingHomDef_4 p K m N aux_sym_2554) l) := by
  show aux_sym_6310.aux_sym_3264 _ _ m (WittVector.map _ (∑ k, _))
  rw [map_sum]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun k _ => ?_
  rw [map_mul, witt_ring_hom_lem_21, MvPolynomial.algebraMap_eq]
  refine (aux_sym_6310.aux_sym_3264.mul (witt_ring_hom_lem_16 _ (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) m (aux_sym_2554 l k)) ?_).aux_lem_439 (zero_add _)
  refine witt_ring_hom_lem_12 _ (auxDef_7157 p K m N e) k ?_
  have h := ((finset_lem_4 (p := p) (K := K) m (0 : Fin (N + 1))).pow (e k)).mul (finset_lem_4 (p := p) (K := K) m k.succ)
  refine (h.mono AuxNs2270.aux_mono_lem_158 ?_)
  have := he k
  push_cast
  omega
end h_step_15529

section H1
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

theorem mem_of_witt_matrix_lem_3 {K : Type} [Field K] (m : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ aux_decl_916 N t)
    (aux_sym_2554 : Matrix (Fin N) (Fin N) (WittVector p K)) {Q : AuxStruct4 K fun _ : Fin N => m + 1} {γ : ℝ}
    (hQ : Q ∈ submoduleDef_45 p (fun _ : Fin N => m + 1) K 1 γ) :
    ev K (fun _ : Fin N => m + 1) (auxDef_7157 p K m N e) (ev K (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4 p K m N aux_sym_2554) Q) ∈
      submoduleDef_45 p (fun _ : Fin (N + 1) => m + 1) K 1 ((aux_decl_916 N t + 1) * γ) := by
  rw [aux_eq_lem_16167 (ev K (fun _ : Fin N => m + 1) (auxDef_7157 p K m N e)) (wittMatrixRingHomDef_4 p K m N aux_sym_2554) Q]
  have h := mem_of_finset_lem_105 _ (aux_decl_916 N t + 1) (ring_hom_finset_of_witt_lem (aux_decl_916 N t) e he aux_sym_2554) hQ
  push_cast at h
  exact h

private theorem det_of_witt_matrix_lem (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (aux_sym_6395 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (aux_sym_6395 i f)

theorem det_coeff_ne_zero_of_witt_lem_4 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (aux_sym_6395 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    (auxDef_11288 p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (aux_sym_1256.aux_sym_7932 p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (det_of_witt_matrix_lem p N q d σ B aux_sym_6395 i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold auxDef_11288 at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem finset_of_witt_lem (M : ℤ) (i : Fin d) (g : auxDef_1885 N q (aux_decl_916 N t))
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (k : Fin (N + 1)) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1)
      Finset.univ) 1 (aux_sym_10064 N q t) (wittRingHomSumDef_6 p N q d t M i g a k) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [wittRingHomSumDef_6, Fin.cases_zero]
    exact finset_lem_4 _ _
  · simp only [wittRingHomSumDef_6, Fin.cases_succ]
    exact witt_ring_hom_lem_24 _ (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) _ _ fun b => finset_lem_4 _ _

theorem coeff_mem_of_witt_lem_12 (M : ℤ) (i : Fin d) (g : auxDef_1885 N q (aux_decl_916 N t))
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (k : Fin (N + 1)) {l : ℕ} (hl : l < aux_sym_10064 N q t + 1) :
    (wittRingHomSumDef_6 p N q d t M i g a k).coeff l ∈ submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
      (aux_sym_1256.aux_sym_7932 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (aux_sym_10064 N q t + 1)) := by
  have h := coeff_mem_of_witt_finset_lem_2 (c := 1) (finset_of_witt_lem p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem coeff_mem_of_witt_lem_13 (i : Fin d) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (j : Fin N) {l : ℕ}
    (hl : l < aux_sym_10064 N q t + 1) :
    (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i a j).coeff l ∈
      submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (aux_sym_10064 N q t + 1)) := by
  have h := coeff_mem_of_witt_finset_lem_2 (c := 1)
    (witt_ring_hom_lem_24 _ (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) a _ fun b => finset_lem_4 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin d) _ (AuxNs4022.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem coeff_mem_of_witt_matrix_lem_6 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : auxDef_1885 N q (aux_decl_916 N t))
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (j : Fin N) {l : ℕ} (hl : l < aux_sym_10064 N q t + 1) :
    (wittMatrixRingHomDef_13 p N q d t σ B M i g a j).coeff l ∈
      submoduleDef_85 p (fun _ : auxDef_11688 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (aux_sym_10064 N q t + 1)) :=
  coeff_mem_of_witt_finset_lem
    (witt_ring_hom_lem_24 _ (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) _ _ fun k =>
      witt_ring_hom_lem_24 _ (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) a _ fun b => finset_lem_4 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ι := auxDef_11688 N q d (aux_decl_916 N t) × Fin d) _ _)
    (witt_ring_hom_lem_24 _ (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) _ _ fun k =>
      witt_ring_hom_lem_24 _ (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) a _ fun b => finset_lem_78 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ι := auxDef_11688 N q d (aux_decl_916 N t) × Fin d) _ _) hl

theorem coeff_mem_of_witt_matrix_lem_3 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : auxDef_1885 N q (aux_decl_916 N t))
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (j : Fin N) {l : ℕ} (hl : l < aux_sym_10064 N q t + 1) :
    (wittMatrixRingHomDef_2 p N q d t σ B M i g a j).coeff l ∈
      submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1
        ((aux_decl_916 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (aux_sym_10064 N q t + 1))) := by
  have hX : X (⟨(j, l), hl⟩ : aux_sym_384 fun _ : Fin N => aux_sym_10064 N q t + 1) ∈
      submoduleDef_45 p (fun _ : Fin N => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (aux_sym_10064 N q t + 1)) := by
    have h := aux_sym_6310.aux_mem_lem_2527 (R := aux_sym_1256.aux_sym_7932 p)
      (fun v : aux_sym_384 (fun _ : Fin N => aux_sym_10064 N q t + 1) => (aux_sym_6278 p (aux_sym_10064 N q t + 1) Finset.univ v : ℤ)) ⟨(j, l), hl⟩
    have hw : (aux_sym_6278 (dep := fun _ : Fin N => aux_sym_10064 N q t + 1) p (aux_sym_10064 N q t + 1) Finset.univ ⟨(j, l), hl⟩ : ℤ) =
        (p : ℤ) ^ l := by
      simp [aux_sym_6278]
    rw [hw] at h
    exact mem_of_finset_lem_59 (x := (p : ℤ) ^ l) h (le_of_eq (by push_cast; ring))
  have h1 := mem_of_witt_matrix_lem_3 p N t (aux_sym_10064 N q t) (fun k => (g.2 k : ℕ)) (fun k => Nat.lt_succ_iff.mp (g.2 k).2)
    (auxDef_11288 p N q d σ B i g.1) hX
  have h2 := mem_of_finset_lem_105 _ 1 (finset_of_witt_lem p N q d t M i g a) h1
  rw [Nat.cast_one, one_mul] at h2
  have he : (wittMatrixRingHomDef_2 p N q d t σ B M i g a j).coeff l =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin (N + 1) => aux_sym_10064 N q t + 1) (wittRingHomSumDef_6 p N q d t M i g a)
        (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1)
          (auxDef_7157 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N fun k => (g.2 k : ℕ))
          (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1)
            (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N (auxDef_11288 p N q d σ B i g.1)) (X ⟨(j, l), hl⟩))) := by
    have hx : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1)
        (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N (auxDef_11288 p N q d σ B i g.1)) (X ⟨(j, l), hl⟩) =
        (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N (auxDef_11288 p N q d σ B i g.1) j).coeff l := aux_lem_23598 _ _
    rw [hx]
    simp only [wittMatrixRingHomDef_2, aux_sym_3628.map, WittVector.map_coeff]
    rfl
  rw [he]
  exact h2

private theorem sum_eq_lem_239 {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A) (β : Fin N → Fin N → A)
    (aux_sym_6346 aux_sym_3528 u : A) (e : Fin N → ℕ) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A) (j : Fin N)
    (hm : aux_sym_6346 * aux_sym_3528 = 1) (h_step_38914 : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u ^ e k * ∑ b, aux_sym_6346 * a b * y' k b) +
      ∑ k, c k * aux_sym_6346 * ∑ b, a b * (aux_sym_3528 * ∑ l, β k l * y b l - u ^ e k * y' k b) := by
  have h1 : ∀ k, c k * (u ^ e k * ∑ b, aux_sym_6346 * a b * y' k b) +
      c k * aux_sym_6346 * ∑ b, a b * (aux_sym_3528 * ∑ l, β k l * y b l - u ^ e k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u ^ e k * (aux_sym_6346 * a b * y' k b)) +
        c k * aux_sym_6346 * (a b * (aux_sym_3528 * ∑ l, β k l * y b l - u ^ e k * y' k b)) = a b * ∑ l, c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u ^ e k * ∑ b, aux_sym_6346 * a b * y' k b) = ∑ b, c k * (u ^ e k * (aux_sym_6346 * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * aux_sym_6346 * ∑ b, a b * (aux_sym_3528 * ∑ l, β k l * y b l - u ^ e k * y' k b) =
        ∑ b, c k * aux_sym_6346 * (a b * (aux_sym_3528 * ∑ l, β k l * y b l - u ^ e k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, h_step_38914 l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem witt_ring_hom_of_matrix_lem_4 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : auxDef_1885 N q (aux_decl_916 N t)) (k : Fin N) (b : Fin (N - 1)) :
    wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1) (auxDef_9475 N q d t g k b, i) =
      (M : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)) ^ aux_decl_916 N t *
          ∑ l, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p)
              fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (σ i (B g.1 k l)) *
            aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y b l, i) -
        aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.u g, i) ^ (g.2 k : ℕ) *
          aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y' g k b, i) := by
  simp only [wittMatrixRingHomDef_12, mvpolyMatrixDef_10, mvpolyMatrixSumDef_11, auxDef_9475, mvpolyMatrixSumDef_12, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem witt_ring_hom_of_matrix_lem_6 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : auxDef_1885 N q (aux_decl_916 N t))
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (j : Fin N) :
    WittVector.truncate (aux_sym_10064 N q t + 1) (wittMatrixRingHomDef_2 p N q d t σ B M i g a j) =
      WittVector.truncate (aux_sym_10064 N q t + 1) (∑ k, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (auxDef_11288 p N q d σ B i g.1 j k) *
        (aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (wittDef_28 p N t M) * WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (a b) * aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y' g k b, i))) := by
  have h := witt_ring_hom_of_matrix_lem_8 p (aux_sym_10064 N q t) N (fun k => (g.2 k : ℕ)) (auxDef_11288 p N q d σ B i g.1)
    (wittRingHomSumDef_6 p N q d t M i g a) j
  have e1 : wittMatrixRingHomDef_2 p N q d t σ B M i g a j =
      WittVector.map (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin (N + 1) => aux_sym_10064 N q t + 1) (wittRingHomSumDef_6 p N q d t M i g a) :
          AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin (N + 1) => aux_sym_10064 N q t + 1) →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)
        (WittVector.map (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1)
            (auxDef_7157 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N fun k => (g.2 k : ℕ)) :
            AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin N => aux_sym_10064 N q t + 1) →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : Fin (N + 1) => aux_sym_10064 N q t + 1))
          (wittMatrixRingHomDef_4 p (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t) N (auxDef_11288 p N q d σ B i g.1) j)) := by
    simp only [wittMatrixRingHomDef_2, aux_sym_3628.map, AlgHom.toRingHom_eq_coe]
  have e2 : ∑ k, WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)) (auxDef_11288 p N q d σ B i g.1 j k) *
      (wittRingHomSumDef_6 p N q d t M i g a 0 ^ (g.2 k : ℕ) * wittRingHomSumDef_6 p N q d t M i g a k.succ) = ∑ k, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (auxDef_11288 p N q d σ B i g.1 j k) *
        (aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (wittDef_28 p N t M) * WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (a b) * aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y' g k b, i)) := by
    simp only [wittRingHomSumDef_6, Fin.cases_zero, Fin.cases_succ, MvPolynomial.algebraMap_eq, map_mul]
  rw [e1, h, e2]

private theorem witt_ring_hom_of_matrix_lem_7 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : auxDef_1885 N q (aux_decl_916 N t)) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (j : Fin N) :
    WittVector.truncate (aux_sym_10064 N q t + 1) (wittMatrixRingHomDef_14 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a j) =
      WittVector.truncate (aux_sym_10064 N q t + 1) (∑ k, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (auxDef_11288 p N q d σ B i g.1 j k) * WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (wittDef_28 p N t M) *
        ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (a b) * ((M : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)) ^ aux_decl_916 N t *
          ∑ l, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (σ i (B g.1 k l)) * aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y b l, i) -
            aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.u g, i) ^ (g.2 k : ℕ) * aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y' g k b, i))) := by
  have h_step_38735 : WittVector.truncate (aux_sym_10064 N q t + 1) (wittMatrixRingHomDef_14 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a j) =
      WittVector.truncate (aux_sym_10064 N q t + 1)
        (∑ k, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (auxDef_11288 p N q d σ B i g.1 j k * wittDef_28 p N t M) *
          ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (a b) * wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1) (auxDef_9475 N q d t g k b, i)) := by
    simp only [wittMatrixRingHomDef_14, wittMatrixRingHomDef_13, aux_sym_3628.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, witt_ring_hom_lem_21,
      MvPolynomial.algebraMap_eq, witt_ring_hom_eq_lem_6]
  have aux_sym_7858 : (∑ k, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (auxDef_11288 p N q d σ B i g.1 j k * wittDef_28 p N t M) *
      ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (a b) * wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1) (auxDef_9475 N q d t g k b, i)) = ∑ k, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (auxDef_11288 p N q d σ B i g.1 j k) * WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (wittDef_28 p N t M) *
        ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (a b) * ((M : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)) ^ aux_decl_916 N t *
          ∑ l, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (σ i (B g.1 k l)) * aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y b l, i) -
            aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.u g, i) ^ (g.2 k : ℕ) * aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y' g k b, i)) := by
    simp only [map_mul, witt_ring_hom_of_matrix_lem_4]
  rw [h_step_38735, aux_sym_7858]

theorem witt_of_matrix_det_lem (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (aux_sym_6395 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : auxDef_1885 N q (aux_decl_916 N t))
    (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (j : Fin N) :
    WittVector.truncate (aux_sym_10064 N q t + 1) (wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i a j) =
      WittVector.truncate (aux_sym_10064 N q t + 1)
        ((wittMatrixRingHomDef_2 p N q d t σ B M i g a + wittMatrixRingHomDef_14 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a) j) := by
  have aux_sym_7333 : (M : WittVector p (aux_sym_1256.aux_sym_7932 p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (aux_sym_1256.aux_sym_7932 p)).coeff 0 = (M : aux_sym_1256.aux_sym_7932 p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p M).1 h0)
  have hm : WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (wittDef_28 p N t M) * (M : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)) ^ aux_decl_916 N t = 1 := by
    have h1 : wittDef_28 p N t M * (M : WittVector p (aux_sym_1256.aux_sym_7932 p)) ^ aux_decl_916 N t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ aux_sym_7333).pow _)
    have h2 := congrArg (WittVector.map (p := p) (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have h_step_38914 : ∀ l, ∑ k, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (auxDef_11288 p N q d σ B i g.1 j k) * WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (σ i (B g.1 k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : auxDef_11288 p N q d σ B i g.1 * (B g.1).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (det_of_witt_matrix_lem p N q d σ B aux_sym_6395 i g.1)
    have h := congrArg (fun A => WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : wittRingHomSumDef_5 p N q d t (aux_sym_10064 N q t + 1) i a j = (∑ k, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (auxDef_11288 p N q d σ B i g.1 j k) *
        (aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (wittDef_28 p N t M) * WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (a b) * aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y' g k b, i))) + (∑ k, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (auxDef_11288 p N q d σ B i g.1 j k) * WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (wittDef_28 p N t M) *
        ∑ b, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (a b) * ((M : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)) ^ aux_decl_916 N t *
          ∑ l, WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (σ i (B g.1 k l)) * aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y b l, i) -
            aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.u g, i) ^ (g.2 k : ℕ) * aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y' g k b, i))) := by
    simp only [wittRingHomSumDef_5]
    exact sum_eq_lem_239 (fun k => WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (auxDef_11288 p N q d σ B i g.1 j k)) (fun k l => WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (σ i (B g.1 k l)))
      (WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (wittDef_28 p N t M)) ((M : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)) ^ aux_decl_916 N t) (aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.u g, i)) (fun k => (g.2 k : ℕ))
      (fun b => WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (a b)) (fun b l => aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y b l, i)) (fun k b => aux_sym_3790 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (AuxNs4022.y' g k b, i)) j hm h_step_38914
  rw [key, Pi.add_apply, map_add, map_add, witt_ring_hom_of_matrix_lem_6, witt_ring_hom_of_matrix_lem_7]

private theorem witt_ring_hom_lem_8 {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ) (h_step_5712 : ι' → ℕ)
    (z : aux_sym_3628 p ι (AuxStruct4 K h_step_5712)) (c : κ → WittVector p K) (w : κ → WittVector p (AuxStruct4 K dep)) :
    WittVector.map (ev K dep z : AuxStruct4 K dep →+* AuxStruct4 K h_step_5712) (∑ b, WittVector.map (C : K →+* AuxStruct4 K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* AuxStruct4 K h_step_5712) (c b) * WittVector.map (ev K dep z : AuxStruct4 K dep →+* AuxStruct4 K h_step_5712) (w b) := by
  simp only [map_sum, map_mul, witt_ring_hom_lem_21, MvPolynomial.algebraMap_eq]

private theorem finset_of_witt_matrix_lem (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : auxDef_1885 N q (aux_decl_916 N t)) (k : Fin N) (b : Fin (N - 1)) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) (aux_sym_10064 N q t + 1)
      Finset.univ) ((aux_decl_916 N t + 1 : ℕ) : ℤ) (aux_sym_10064 N q t)
      (wittMatrixRingHomDef_12 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ (aux_sym_10064 N q t + 1) (auxDef_9475 N q d t g k b, i)) := by
  rw [witt_ring_hom_of_matrix_lem_4, sub_eq_add_neg]
  have hM' : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
      (aux_sym_10064 N q t + 1) Finset.univ) 0 (aux_sym_10064 N q t)
      (M : WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p)
      fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1)) M]
    exact witt_ring_hom_lem_16 _ (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) _ _
  have h1 := (hM'.pow (aux_decl_916 N t)).mul (witt_ring_hom_lem_24 _ (fun c => aux_sym_6310.aux_mem_lem_2219 _ c)
    (fun l => σ i (B g.1 k l)) _ fun l => finset_lem_4 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin d) (aux_sym_10064 N q t) (AuxNs4022.y b l, i))
  have h2 := ((finset_lem_4 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin d) (aux_sym_10064 N q t) (AuxNs4022.u g, i)).pow (g.2 k : ℕ)).mul
    (finset_lem_4 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ι := AuxNs4022 N q d (aux_decl_916 N t) × Fin d) (aux_sym_10064 N q t) (AuxNs4022.y' g k b, i))
  have hg : (g.2 k : ℕ) ≤ aux_decl_916 N t := Nat.lt_succ_iff.mp (g.2 k).2
  refine (h1.mono AuxNs2270.aux_mono_lem_158 ?_).add (h2.mono AuxNs2270.aux_mono_lem_158 ?_).aux_sym_191
  · push_cast
    omega
  · push_cast
    omega

theorem coeff_mem_of_witt_matrix_lem_4 (σ : Fin d → (R →+* WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_step_30785 : Fin d → Fin q) (M M₀ : ℤ) (aux_sym_4775 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : auxDef_1885 N q (aux_decl_916 N t)) (a : Fin (N - 1) → WittVector p (aux_sym_1256.aux_sym_7932 p)) (j : Fin N) {l : ℕ}
    (hl : l < aux_sym_10064 N q t + 1) :
    (wittMatrixRingHomDef_14 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a j).coeff l ∈
      submoduleDef_45 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p) 1
        ((aux_decl_916 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (aux_sym_10064 N q t + 1))) := by
  have hz : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : AuxNs4022 N q d (aux_decl_916 N t) × Fin d => aux_sym_10064 N q t + 1) (aux_sym_1256.aux_sym_7932 p)
      (aux_sym_10064 N q t + 1) Finset.univ) ((aux_decl_916 N t + 1 : ℕ) : ℤ) (aux_sym_10064 N q t)
      (wittMatrixRingHomDef_14 p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g a j) := by
    simp only [wittMatrixRingHomDef_14, wittMatrixRingHomDef_13, aux_sym_3628.map, AlgHom.toRingHom_eq_coe, witt_ring_hom_lem_8]
    exact witt_ring_hom_lem_24 _ (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) _ _ fun k =>
      witt_ring_hom_lem_24 _ (fun c => aux_sym_6310.aux_mem_lem_2219 _ c) a _ fun b =>
        witt_ring_hom_lem_12 _ _ _ (finset_of_witt_matrix_lem p N q d t σ B h_step_30785 M M₀ aux_sym_4775 j₁ j₂ i g k b)
  have h := coeff_mem_of_witt_finset_lem_2 hz hl
  push_cast at h
  exact h
end H1

end aux_sym_5167.AuxNs191.AuxNs380
