import Proofs.WittVector.WittMvpolyMatrix73
import Proofs.WittVector.WittMvpolyAlgHom5
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.WittVector.WittMvpolyRingHom7
import Foundations.WittVector.WittMvpolyPoly2
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section AuxNs1889
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem witt_eq_of_ring_hom_lem_4 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [AuxNs5079.witt_coeff_iff_lem_4] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

theorem witt_ring_hom_eq_lem_6 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : aux_sym_3628 p ι
    S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : AuxStruct4 K (fun _ : ι => n) →+* S)
      (aux_sym_3790 p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine AuxNs5079.witt_coeff_iff_lem_4.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((aux_sym_3790 p (fun _ : ι => n) K l).coeff j) = _
  rw [show (aux_sym_3790 p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : aux_sym_384 fun _ : ι => n) from
      dif_pos hj]
  exact aux_lem_23598 z _

theorem witt_ring_hom_lem_21 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : aux_sym_3628 p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : AuxStruct4 K dep →+* S) (WittVector.map (C : K →+* AuxStruct4 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

theorem witt_ring_hom_lem_16 {ι : Type} {dep : ι → ℕ} (Φ : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep)) (hΦ : ∀ c : K, C c ∈
    Φ.F 0) (m : ℕ)
    (c : WittVector p K) : aux_sym_6310.aux_sym_3264 Φ 0 m (WittVector.map (C : K →+* AuxStruct4 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

theorem witt_ring_hom_lem_24 {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : aux_sym_6310.aux_sym_6440 (AuxStruct4 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (AuxStruct4
        K dep))
    (hw : ∀ b, aux_sym_6310.aux_sym_3264 Φ γ m (w b)) : aux_sym_6310.aux_sym_3264 Φ γ m (∑ b, WittVector.map (C : K →+* AuxStruct4 K dep) (c b)
        * w b) :=
  aux_sym_6310.aux_sym_3264.aux_sym_39 fun b _ => ((witt_ring_hom_lem_16 Φ hΦ m (c b)).mul (hw b)).aux_lem_439 (zero_add γ)

theorem witt_ring_hom_lem_12 {ι ι' : Type} {h_step_5712 : ι' → ℕ} (Φ : aux_sym_6310.aux_sym_6440 (AuxStruct4 K h_step_5712)) {γ : ℤ} {m :
    ℕ}
    (z : aux_sym_3628 p ι (AuxStruct4 K h_step_5712)) (l : ι) (h : aux_sym_6310.aux_sym_3264 Φ γ m (z l)) :
    aux_sym_6310.aux_sym_3264 Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : AuxStruct4 K (fun _ : ι => m + 1) →+* AuxStruct4 K
        h_step_5712)
      (aux_sym_3790 p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [AuxNs5079.witt_coeff_iff_lem_4.1 (witt_ring_hom_eq_lem_6 (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem finset_lem_4 (m : ℕ) (l : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (aux_sym_3790 p (fun _ : ι => m + 1)
        K l) :=
  (mem_of_finset_lem_39 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).aux_lem_439 (by simp)

omit [Fact p.Prime] in
theorem finset_lem_78 (m : ℕ) (l : ι) :
    aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v : aux_sym_384 (fun _ : ι => m + 1) => -(aux_sym_6278 p (m + 1) Finset.univ v :
        ℤ)) (-1) m
      (aux_sym_3790 p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (aux_sym_3790 p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : aux_sym_384 fun _ : ι => m + 1)
      from dif_pos hj']
  have h := aux_sym_6310.aux_mem_lem_2527 (R := K) (fun v : aux_sym_384 (fun _ : ι => m + 1) => -(aux_sym_6278 p (m + 1)
      Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(aux_sym_6278 (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p
      : ℤ) ^ j := by
    simp [aux_sym_6278]
  rwa [hw] at h

theorem mem_of_finset_lem_59 {m : ℕ} {P : AuxStruct4 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p :
        ℝ) ^ (m + 1) ≤ γ) :
    P ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 γ := by
  have h := AuxNs2270.aux_mem_lem_2684 (p := p) (fun _ => le_rfl) hP
  simp only [AuxNs2270.finset_eq_lem_42] at h
  exact aux_sym_6919.2 fun a ha => (aux_sym_6919.1 h a ha).trans hx

theorem coeff_mem_of_witt_finset_lem_2 {m : ℕ} {z : WittVector p (AuxStruct4 K fun _ : ι => m + 1)} {c : ℕ}
    (hz : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl :
        l < m + 1) :
    z.coeff l ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  mem_of_finset_lem_59 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

theorem coeff_mem_of_witt_finset_lem {m : ℕ} {z : WittVector p (AuxStruct4 K fun _ : ι => m + 1)}
    (hu : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : aux_sym_6310.aux_sym_3264 (aux_sym_6310.mvpolyFinsetFinsuppDef_3 K fun v : aux_sym_384 (fun _ : ι => m + 1) => -(aux_sym_6278 p (m + 1) Finset.univ v :
        ℤ)) (-1) m z)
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
  have hw : Finsupp.weight (aux_sym_6278 p (m + 1) Finset.univ) a = p ^ l := le_antisymm (h_step_48525 a ha) (h2' a
      ha)
  have h3 := finsupp_eq_of_finset_lem_6 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ a
  simp only [AuxNs2270.finset_eq_lem_42, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end AuxNs1889
end aux_sym_4781.AuxNs4098
