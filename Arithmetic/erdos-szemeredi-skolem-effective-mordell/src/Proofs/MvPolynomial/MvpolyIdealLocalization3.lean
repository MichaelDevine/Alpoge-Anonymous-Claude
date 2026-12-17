module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.Measure.MeasureDerivationMvpolyEq2
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 aux_sym_5167.AuxStruct51 aux_sym_5167.aux_sym_6953 Fintype
open scoped Nat

variable {g : ℕ}

private theorem aux_lem_3156 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : aux_sym_9536 a y x) : aux_sym_9536 b y x := by
  obtain ⟨P, hP, hb, hx⟩ := h
  exact ⟨P, hP, (aux_lem_31905 (Option τ) (Option τ) a b P P).1 hab hb, hx⟩

private theorem aux_sym_5016 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem aux_le_lem_8254 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : ∀ n, b ≤ G^[n] b
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (aux_le_lem_8254 hG b n).trans (aux_sym_5016 hG _)

private theorem aux_le_lem_4163 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (aux_le_lem_8254 hG b k)

private theorem aeval_mem_of_mvpoly_subring_lem {K ι : Type} [CommRing K] (S : Subring K) (v : ι → K) (aux_sym_6589 : ∀ l, v l ∈ S)
    (P : MvPolynomial ι ℤ) : aeval v P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact S.add_mem hp hq
  | mul_X p l hp => simpa using S.mul_mem hp (aux_sym_6589 l)

theorem ring_hom_aeval_of_mvpoly_lem {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hA : auxDef_3832 G) {s : ℕ}
    (aux_sym_2965 : auxDef_11311 s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, aux_sym_388 s (H i)) (h_step_8519 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (aux_sym_6804 : 0 < N) (hN : (G^[10] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (hV : idealLocalizationRingHomDef G) [LinearOrder ι] (hg : ∀ i, mvpolyAevalDef_39 (aux_decl_45 K (D i)) y)
    (aux_sym_4595 : ∀ i, auxDef_2636 (aux_decl_45 K (D i)) y) (i : κ) (B' : Type) [CommRing B'] [Algebra (aux_decl_45 K (D i)) B']
    (q m : ℕ) (hm : G^[20] s ≤ m) :
    AuxNs41.AuxNs5088 (AuxNs41.mvpolyLinearMapIdealDef (RingHom.ker (aeval (R := aux_decl_45 K (D i)) y)) (Unit →₀ B'))
      (AuxNs41.mvpolySubmoduleLinearMapDef (RingHom.ker (aeval (R := aux_decl_45 K (D i)) y)) (Unit →₀ B')) q m := by
  classical
  obtain ⟨τ, _, y₀, hind, hτ, h_step_42227, hsize⟩ := aux_sym_2965
  set E : AuxNs1828 := AuxNs1828.mk K τ y₀ hind with hE
  set h : K := algebraMap R K (aeval w (H i)) with hh
  let w' : Option Λ → K := fun o => o.elim h⁻¹ fun l => algebraMap R K (w l)
  have aux_sym_5060 : ∀ P : MvPolynomial Λ ℤ, algebraMap R K (aeval w P) = aeval (fun l => algebraMap R K (w l)) P := by
    intro P
    induction P using MvPolynomial.induction_on <;> simp_all
  have aux_sym_8602 : h ≠ 0 := (map_ne_zero_iff _ hinj).2 (h_step_8519 i)
  have hd : algebraMap R K (D i) = (N : K) * h := by rw [hD i, map_mul, map_natCast]
  have hsub : (aux_decl_45 K (D i)).toSubring = subringDef_8 N w' := by
    apply le_antisymm
    · change (Algebra.adjoin R {(algebraMap R K (D i))⁻¹}).toSubring ≤ _
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro x (⟨r, rfl⟩ | hx)
      · obtain ⟨P, rfl⟩ := hw r
        rw [aux_sym_5060]
        exact aeval_mem_of_mvpoly_subring_lem _ _
          (fun l => Subring.subset_closure (Set.mem_insert_of_mem _
            (show algebraMap R K (w l) ∈ Set.range w' from ⟨some l, rfl⟩))) P
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, hd, mul_inv]
        exact Subring.mul_mem _ (Subring.subset_closure (Set.mem_insert _ _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ (show h⁻¹ ∈ Set.range w' from ⟨none, rfl⟩)))
    · rw [subringDef_8, Subring.closure_le]
      rintro x (rfl | ⟨o, rfl⟩)
      · have hx : (N : K)⁻¹ = h * (algebraMap R K (D i))⁻¹ := by
          rw [hd]
          field_simp
        rw [SetLike.mem_coe, Subalgebra.mem_toSubring, hx]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
      · rw [SetLike.mem_coe, Subalgebra.mem_toSubring]
        cases o with
        | none =>
          have hx : h⁻¹ = (N : K) * (algebraMap R K (D i))⁻¹ := by
            rw [hd, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 aux_sym_6804.ne'), one_mul]
          change h⁻¹ ∈ _
          rw [hx]
          exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ N) (Algebra.subset_adjoin rfl)
        | some l => exact Subalgebra.algebraMap_mem _ (w l)
  have hs1 : s + 1 ≤ G s := le_trans (by omega) ((Nat.le_self_pow (by omega) (s + 2)).trans (hG.2 s))
  have hcard := h_step_42227
  rw [Fintype.card_sum] at hcard
  have hw' : E.AuxStruct302 (G s) w' := by
    refine ⟨hτ.trans (aux_sym_5016 hG s), ?_, fun o => ?_⟩
    · rw [Fintype.card_option]
      omega
    · cases o with
      | none =>
        refine (hA.1.1.2.1 E s Λ).1 (fun l => algebraMap R K (w l)) h⁻¹ (fun l => hsize (.inl l))
          ⟨1, H i, ?_, hH i, ?_, ?_⟩
        · simpa using (aux_lem_31905 Λ Λ s s 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        · rw [← aux_sym_5060]
          exact aux_sym_8602
        · rw [← aux_sym_5060, map_one, ← hh, mul_inv_cancel₀ aux_sym_8602]
      | some l => exact aux_lem_3156 (aux_sym_5016 hG s) (hsize (.inl l))
  have hy' : E.AuxStruct302 (G s) y :=
    ⟨hτ.trans (aux_sym_5016 hG s), by omega, fun a => aux_lem_3156 (aux_sym_5016 hG s) (hsize (.inr a))⟩
  have h_step_41074 : (G (G s))! ∣ N :=
    (Nat.factorial_dvd_factorial (aux_le_lem_4163 hG (by norm_num : 2 ≤ 10) s)).trans hN
  have key : ∀ T : Subring K, T = subringDef_8 N w' →
      (∀ F ∈ RingHom.ker (aeval (R := T) y), ∀ m, homogeneousComponent m F ∈ RingHom.ker (aeval (R := T) y)) →
      (∀ a, Module.Flat T (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := T) y)) (X a)))) →
      ∀ (B' : Type) [CommRing B'] [Algebra T B'] (q m : ℕ), G (G s) ≤ m →
        AuxNs41.AuxNs5088 (AuxNs41.mvpolyLinearMapIdealDef (RingHom.ker (aeval (R := T) y)) (Unit →₀ B'))
          (AuxNs41.mvpolySubmoduleLinearMapDef (RingHom.ker (aeval (R := T) y)) (Unit →₀ B')) q m := by
    rintro T rfl hhom aux_sym_10493 B' _ _ q m hm
    exact hV E (G s) (Option Λ) ι w' y N hw' hy' aux_sym_6804.ne' h_step_41074 hhom aux_sym_10493 B' Unit q m hm
  exact key (aux_decl_45 K (D i)).toSubring hsub
    (fun F hF m => by
      rw [RingHom.mem_ker] at hF ⊢
      exact hg i F hF m)
    (fun c => ideal_localization_lem_5 hy (hg i) c (aux_sym_4595 i c)) B' q m
    ((aux_le_lem_4163 hG (by norm_num : 2 ≤ 20) s).trans hm)

end aux_sym_5167.aux_sym_6953.AuxNs5683
