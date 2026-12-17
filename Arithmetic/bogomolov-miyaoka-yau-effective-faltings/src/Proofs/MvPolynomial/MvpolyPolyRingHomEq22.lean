module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48
public import Proofs.Ideal.IdealLocalizationRingHomExists

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6848
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem aeval_of_mvpoly_lem_11 {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (x : σ → A) (p : MvPolynomial σ ℤ) :
    k (aeval x p) = aeval (k ∘ x) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem aux_lem_21223 {K : Type} [CommRing K] [Algebra ℚ K] {B S : Subalgebra ℚ K} (h : B ≤ S) {x : K}
    (hx : IsIntegral B x) : IsIntegral S x := by
  obtain ⟨p, hm, hp⟩ := hx
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, by rw [Polynomial.eval₂_map]; exact hp⟩

theorem sum_eq_of_mvpoly_option_lem {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
    {r : ℕ} {ι : Type} [Fintype ι] (y : Fin r → K) (hy : AlgebraicIndependent ℚ y) (w : ι → K)
    (hw : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (w i)) (t : ι → ℤ) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) P = 0)
    (hgen : ∀ Q : MvPolynomial (Option (Fin r)) ℚ,
      aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) Q = 0 → P ∣ Q)
    (y' : Fin r → L) (α : L) (hα : aeval (fun o : Option (Fin r) => o.elim α y') P = 0) :
    ∃ v : ι → L, AuxNs3351 (Sum.elim y w) (Sum.elim y' v) ∧ ∑ i, (t i : L) * v i = α := by
  classical
  set u : K := ∑ i, (t i : K) * w i with h_step_24134
  let aux_sym_2052 : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] K := aeval fun o => o.elim u y
  let aux_sym_551 : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] L := aeval fun o => o.elim α y'
  have aux_sym_5181 : ∀ p, aux_sym_2052 p = 0 → aux_sym_551 p = 0 := fun p hp => by
    obtain ⟨q, rfl⟩ := hgen p hp
    rw [map_mul, show aux_sym_551 P = 0 from hα, zero_mul]
  let S0 : Subalgebra ℚ K := aux_sym_2052.range
  let f : MvPolynomial (Option (Fin r)) ℚ →+* S0 := aux_sym_2052.rangeRestrict.toRingHom
  have hf : Function.Surjective f := aux_sym_2052.rangeRestrict_surjective
  let h_step_41719 : S0 →+* L := RingHom.liftOfSurjective f hf ⟨aux_sym_551.toRingHom, fun p hp =>
    RingHom.mem_ker.mpr (aux_sym_5181 p (by simpa [f] using congrArg Subtype.val (RingHom.mem_ker.mp hp)))⟩
  have h_step_20672 : ∀ p, h_step_41719 (f p) = aux_sym_551 p := fun p => RingHom.liftOfSurjective_comp_apply f hf _ p
  let S1 : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range (Sum.elim y w))
  have h_step_47135 : ∀ k, y k ∈ S0 := fun k => ⟨X (some k), by simp [aux_sym_2052]⟩
  have h_step_517 : u ∈ S1 := Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩)
  have h_step_19049 : S0 ≤ S1 := by
    rintro _ ⟨p, rfl⟩
    change aux_sym_2052 p ∈ S1
    induction p using MvPolynomial.induction_on with
    | C a => simpa [aux_sym_2052] using S1.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S1.add_mem hp hq
    | mul_X p o hp =>
      rw [map_mul]
      refine S1.mul_mem hp ?_
      cases o with
      | none => rw [show aux_sym_2052 (X none) = u by simp [aux_sym_2052]]; exact h_step_517
      | some k => rw [show aux_sym_2052 (X (some k)) = y k by simp [aux_sym_2052]]; exact Algebra.subset_adjoin ⟨Sum.inl k, rfl⟩
  letI : Algebra S0 S1 := (Subalgebra.inclusion h_step_19049).toRingHom.toAlgebra
  let χ : S1 →ₐ[S0] K := { toRingHom := S1.val.toRingHom, commutes' := fun _ => rfl }
  have h_step_6899 : Algebra.adjoin ℚ (Set.range y) ≤ S0 := Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact h_step_47135 k)
  have h_step_29459 : ∀ s : S1, IsIntegral S0 (s : K) := by
    have hle : S1 ≤ (integralClosure S0 K).restrictScalars ℚ := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
      cases j with
      | inl k => exact isIntegral_algebraMap (R := S0) (A := K) (x := ⟨y k, h_step_47135 k⟩)
      | inr i => exact aux_lem_21223 h_step_6899 (hw i)
    intro s
    have := hle s.2
    rwa [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at this
  obtain ⟨ψ, hψ, -⟩ := AuxNs1172.aux_sym_383 (R := S0) (S := S1) (F := K) (L := L) Subtype.val_injective χ 1
    one_ne_zero (fun s => ⟨0, by rw [pow_zero, one_smul]; exact h_step_29459 s⟩) h_step_41719 (by rw [map_one]; exact one_ne_zero)
  have h_step_162 : ∀ s : S0, ψ (Subalgebra.inclusion h_step_19049 s) = h_step_41719 s := fun s => RingHom.congr_fun hψ s
  let aux_sym_1281 : Fin r ⊕ ι → S1 := fun j => ⟨Sum.elim y w j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let v : ι → L := fun i => ψ (aux_sym_1281 (Sum.inr i))
  have hgy : ∀ k, ψ (aux_sym_1281 (Sum.inl k)) = y' k := fun k => by
    have : aux_sym_1281 (Sum.inl k) = Subalgebra.inclusion h_step_19049 (f (X (some k))) := Subtype.ext (by simp [aux_sym_1281, f, aux_sym_2052])
    rw [this, h_step_162, h_step_20672]
    simp [aux_sym_551]
  have hgu : ψ ⟨u, h_step_517⟩ = α := by
    have : (⟨u, h_step_517⟩ : S1) = Subalgebra.inclusion h_step_19049 (f (X none)) := Subtype.ext (by simp [f, aux_sym_2052])
    rw [this, h_step_162, h_step_20672]
    simp [aux_sym_551]
  have hcomp : ψ ∘ aux_sym_1281 = Sum.elim y' v := by
    funext j
    cases j with
    | inl k => exact hgy k
    | inr i => rfl
  refine ⟨v, fun F hF => ?_, ?_⟩
  · have h1 : ((aeval aux_sym_1281 F : S1) : K) = 0 := by
      rw [← hF]
      exact aeval_of_mvpoly_lem_11 S1.val.toRingHom aux_sym_1281 F
    have h0 : aeval aux_sym_1281 F = 0 := Subtype.ext h1
    calc aeval (Sum.elim y' v) F = aeval (ψ ∘ aux_sym_1281) F := by rw [hcomp]
      _ = ψ (aeval aux_sym_1281 F) := (aeval_of_mvpoly_lem_11 ψ aux_sym_1281 F).symm
      _ = 0 := by rw [h0, map_zero]
  · have hsum : (∑ i, (t i : S1) * aux_sym_1281 (Sum.inr i)) = ⟨u, h_step_517⟩ := Subtype.ext (by simp [aux_sym_1281, u])
    calc ∑ i, (t i : L) * v i = ψ (∑ i, (t i : S1) * aux_sym_1281 (Sum.inr i)) := by simp [v, map_sum]
      _ = α := by rw [hsum, hgu]

end AuxNs3019.AuxNs3294.AuxNs6848
