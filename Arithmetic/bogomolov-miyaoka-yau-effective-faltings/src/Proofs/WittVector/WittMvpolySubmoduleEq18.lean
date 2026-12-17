import Proofs.WittVector.WittMvpolySubmodule7

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
  aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496 MvPolynomial

namespace AuxNs5610

theorem witt_eq_of_ring_hom_prime_lem {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) :
    WittVector.map f (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map f ξ) := by
  ext k
  have hc : (WittVector.map f ξ).coeff = f ∘ ξ.coeff := funext fun j => WittVector.map_coeff _ _ _
  rw [WittVector.map_coeff, WittVector.coeff_frobenius, WittVector.coeff_frobenius, hc,
    aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem witt_eq_of_ring_hom_prime_lem_2 {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) (i : ℕ) :
    WittVector.map f (wittDef_14 p i ξ) = wittDef_14 p i (WittVector.map f ξ) :=
  Function.Semiconj.iterate_right (fun ξ => witt_eq_of_ring_hom_prime_lem f ξ) i ξ

variable {p : ℕ} [Fact p.Prime] {c : ℕ → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

theorem witt_alg_hom_mem_of_submodule_lem (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (n : ℕ)
    (ξ : WittVector p K) : wittFinsetCoeffDef_4 c n (WittVector.map (algebraMap K S) ξ) ν ∈ N := by
  obtain ⟨g, -, hg⟩ := aux_lem_30607 h0 n ξ ν
  exact hg ▸ aux_sym_8037 h g

theorem witt_alg_hom_mem_of_submodule_lem_2 (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ (s + 1) ∈ N) (n : ℕ)
    (ξ : WittVector p K) : wittFinsetCoeffDef_4 c n (WittVector.map (algebraMap K S) ξ) ν - 1 ∈ N := by
  obtain ⟨g, hg0, hg⟩ := aux_lem_30607 h0 n ξ ν
  exact hg ▸ poly_aeval_mem_of_submodule_lem h hg0

end AuxNs5610

open AuxNs5610 in
theorem aux_decl_682 (h : primeDef_183) : AuxNs5610 := by
  intro p _ ι _ _ dep c K _ _ A _ _ F D n M ν g hb hc y
  have hp0 : (p : A) = 0 := aux_eq_zero_lem_915 K
  have aux_sym_10764 : ∀ w w' : aux_sym_384 dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i =>
    wittFinsetCoeffDef_4 c (dep l) (WittVector.map (algebraMap K A) (wittDef_14 p i (y l))) (ν l i) with he
  have h1 : ∏ β : aux_sym_384 dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [AuxNs3496.finset_prod_eq_lem_13 fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (aux_sym_3628.map (algebraMap K A) y) (aux_sym_6144 p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p dep c A hp0 _ l i, he]
    exact congrArg (fun ξ => wittFinsetCoeffDef_4 c (dep l) ξ (ν l i)) (witt_eq_of_ring_hom_prime_lem_2 _ (y l) i).symm
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.prod_mem_of_finset_lem_5 _ fun l _ => F.prod_mem_of_finset_lem_5 _ fun i _ =>
      witt_alg_hom_mem_of_submodule_lem hc.zero (F.aux_mem_lem_2525 (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.prod_mem_of_finset_lem_3 aux_sym_10764 _ fun l _ => F.prod_mem_of_finset_lem_3 aux_sym_10764 _ fun i hi => ?_
    refine witt_alg_hom_mem_of_submodule_lem_2 hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.aux_mem_lem_2525 (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact aux_sym_10764 _ _ (hs.aux_le_lem_93 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => aux_sym_10764 w w' hw) h4 h3

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
