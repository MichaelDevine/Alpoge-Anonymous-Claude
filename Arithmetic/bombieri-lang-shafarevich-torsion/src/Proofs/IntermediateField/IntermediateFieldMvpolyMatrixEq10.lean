import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix18
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq33
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_10004.aux_sym_1448
open MvPolynomial IntermediateField AuxNs Matrix aux_sym_10004.AuxNs3998
open aux_sym_10004.W (aux_decl_78 eq_of_alg_hom_lem_134 of_alg_hom_lem_199 eval_eq_of_alg_hom_lem aux_eq_lem_1156 aux_sym_10091 aux_lem_3786)
open aux_sym_10583 (aux_sym_407)
noncomputable section
variable {κ K W : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field K] [IsAlgClosed K] [CharZero K] [Field W]
  [IsAlgClosed W] [CharZero W] [Algebra κ K] [Algebra K W] [Algebra κ W] [IsScalarTower κ K W]
  {f g : aux_sym_328 κ 2} {b m : ℕ} {ι : Fin 3 → aux_sym_7951 K 1} {q : aux_sym_7951 K 2} {t : Fin 2 → W} {x x' : Fin 3 → W}

theorem aux_decl_416 (h : AlgebraicIndependent κ x) (h' : AlgebraicIndependent κ x') : ∃ τ : W ≃ₐ[κ] W, τ ∘ x = x' :=
  aux_sym_10583.D.aux_decl_416 (by rw [aux_sym_407, aux_sym_407, (RingHom.injective_iff_ker_eq_bot _).1 h, (RingHom.injective_iff_ker_eq_bot _).1 h'])
theorem aux_sym_6342 (w : auxDef_2554) (d2 : 2 ≤ f.d) (h : AlgebraicIndependent κ x) {Q : aux_sym_7951 W 2} (m : auxDef_76 f b Q) (e : eval x Q = 0) :
    ∃ l, 0 < l ∧ (∃ x₀, AlgebraicIndependent κ x₀ ∧ (f.pow l).aux_sym_387 x₀ = x) ∧ ∀ x', AlgebraicIndependent κ x' →
      (f.pow l).aux_sym_387 x' = x → ∃ θ : W →ₐ[κ] W, Function.Bijective θ ∧ θ ∘ x = x' ∧ aux_decl_78 θ Q ∣ up W (f.pow l) Q := by
  obtain ⟨φ, hφ⟩ := aux_decl_416 (x' := f.aux_sym_387 x) h (algebraicIndependent_iff.2 fun A z =>
    (map_eq_zero_iff _ f.aux_injective_lem_156).1 (h.eq_zero_of_aeval_eq_zero _ ((f.aeval_eq_lem_87 x A).trans z)))
  obtain ⟨l, aux_sym_7933, hl⟩ := (w κ W f d2 b x h).2 φ (congrFun hφ) φ.bijective
  have a : ∀ l, ⇑((φ : W →ₐ[κ] W) ^ l) ∘ x = (f.pow l).aux_sym_387 x := fun l => by
    induction l with
    | zero => exact (f.aux_eq_lem_9012 0 x).symm
    | succ l ih => rw [pow_succ, aux_sym_328.aux_eq_lem_8236, aux_sym_328.aux_eq_lem_12705, ← ih, eq_of_alg_hom_lem_248, ← hφ]; rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : W ≃ₐ[κ] W, (Φ : W →ₐ[κ] W) = (φ : W →ₐ[κ] W) ^ l :=
    ⟨.ofBijective ((φ : W →ₐ[κ] W) ^ l) (by rw [AlgHom.coe_pow]; exact φ.bijective.iterate l), rfl⟩
  have a := a l
  rw [← hΦ] at a hl
  refine ⟨l, aux_sym_7933, ⟨(Φ.symm : W →ₐ[κ] W) ∘ x, h.map' Φ.symm.injective,
    by rw [eq_of_alg_hom_lem_248, ← a]; exact funext fun i => Φ.symm_apply_apply _⟩, fun x' h' e' => ?_⟩
  obtain ⟨τ, rfl⟩ := aux_decl_416 h h'
  have r : ⇑((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) ∘ x = x := funext fun i => Φ.symm_apply_eq.2
    (τ.symm_apply_eq.2 ((congrFun (e'.symm.trans (eq_of_alg_hom_lem_248 _ (τ : W →ₐ[κ] W) x)) i).trans (congrArg τ (congrFun a i).symm)))
  have := map_dvd (aux_decl_78 (τ : W →ₐ[κ] W)) (hl _ (of_alg_hom_lem_199 (σ := (τ.symm.trans Φ.symm : W ≃ₐ[κ] W))
    (τ.symm.trans Φ.symm).bijective m) (by rw [← r, eval_eq_of_alg_hom_lem, e, map_zero])).1
  rw [eq_of_alg_hom_lem_134, show aux_decl_78 (τ : W →ₐ[κ] W) (map ((Φ : W →ₐ[κ] W) : W →+* W) (aux_decl_78 ((τ.symm.trans Φ.symm : W ≃ₐ[κ] W) : W →ₐ[κ] W) Q))
    = Q from MvPolynomial.ext _ _ fun α => by simp [coeff_map], MvPolynomial.map_map] at this
  exact ⟨(τ : W →ₐ[κ] W).comp (τ.symm.trans Φ.symm : W ≃ₐ[κ] W), τ.bijective.comp (τ.symm.trans Φ.symm).bijective,
    funext fun i => congrArg τ (congrFun r i), this⟩

variable (κ) in
def E (s : Fin 2 → W) : aux_sym_7951 W 1 →ₐ[κ] W := (aeval s).restrictScalars κ
theorem aux_eq_lem_1258 {A B : Fin 3 → aux_sym_7951 W 1} (h : ∀ s, E κ s ∘ A = E κ s ∘ B) : A = B :=
  funext fun i => MvPolynomial.funext fun s => congrFun (h s) i
theorem aeval_eval_eq_lem (A : Fin 2 → aux_sym_7951 W 1) (s : Fin 2 → W) : (E κ s ∘ fun i => aeval A (ι i)) = aux_sym_283 ι fun k => eval s (A k) :=
  funext fun i => comp_aeval_apply A ((aeval s).restrictScalars K) (ι i)
theorem aux_lem_241 (I : auxDef_10987) (B : auxDef_2537) (d2 : 2 ≤ f.d) (p : aux_sym_7730 m ι q) (w : aux_sym_4191 f b ι) (ht : AlgebraicIndependent K t) :
    ∃ n, AuxNs6466 (W := W) (aux_sym_283 ι) (f.pow n).aux_sym_211 := by
  obtain ⟨n, ζ, h_step_36665, h⟩ := aux_ne_lem_2 (W := W) d2 w 0 one_pos (J := aux_sym_283 ι) fun s => by rw [pow_one, aux_sym_328.aux_eq_lem_9012]; rfl
  obtain ⟨Δ, h_step_1397, hΔ⟩ := inj (W := W) I B p
  have U : ∀ z s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (C (z k) * X k : aux_sym_7951 W 1)) (ι i)) = aux_sym_283 ι (z * s) :=
    fun z s => (aeval_eval_eq_lem _ s).trans (congrArg _ (funext fun k => by simp))
  refine ⟨n, fun s i z => ?_⟩
  rw [← one_mul s, ← U]
  refine aux_decl_367 _ _ ((U 1 s).trans (.trans (congrArg _ (funext fun k => ?_)) (U (Pi.mulSingle i ζ) s).symm))
    (aux_eq_lem_1258 (κ := κ) fun s => by rw [← eq_of_alg_hom_lem_248, ← eq_of_alg_hom_lem_248, U, U, h, one_mul]) fun c => h_step_36665 ?_
  · rcases eq_or_ne k i with rfl | c
    exacts [by simp [z], by simp [c]]
  · have := hΔ t (Pi.mulSingle i ζ * t) (mt (ht.eq_zero_of_aeval_eq_zero _) h_step_1397) (by rw [← U, ← c, U, one_mul])
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, mul_assoc, mul_comm (t 1),
      mul_left_inj' (mul_ne_zero (ht.ne_zero 0) (ht.ne_zero 1))] at this
    revert this
    exact (Fin.forall_fin_two (p := fun i => (Pi.mulSingle i ζ : Fin 2 → W) 0 = (Pi.mulSingle i ζ : Fin 2 → W) 1 → ζ = 1)).2
      ⟨by simp, by simp [eq_comm]⟩ i
theorem aux_decl_21 (I : auxDef_10987) (B : auxDef_2537) (aux_sym_9191 : auxDef_2554) (d2 : 2 ≤ f.d) (p : aux_sym_7730 m ι q) (w : aux_sym_4191 f b ι)
    (gen : ∀ G : aux_sym_7951 κ 2, q ∣ map (algebraMap κ K) G → G = 0) (ht : AlgebraicIndependent K t) :
    ∃ (l : ℕ) (Z : Finset (aux_sym_7951 κ 2)), 0 < l ∧ Z.Nonempty ∧ (∀ G ∈ Z, AuxNs781 G ∧ AuxNs6466 (W := W) (aux_sym_283 ι) G) ∧
      ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).aux_sym_387 y) G = 0 := by
  have hx : AlgebraicIndependent κ (aux_sym_283 ι t) := algebraicIndependent_iff.2 fun H z => by
    obtain ⟨Z, a, c⟩ := aux_sym_4531 (κ := κ) (aux_decl_194 (W := K) (S := Set.univ) p fun _ _ _ => trivial)
    have := ht.eq_zero_of_aeval_eq_zero _ ((comp_aeval_apply ι ((aeval t).restrictScalars κ) H).trans z)
    refine MvPolynomial.funext fun y => (c y (fun G u => ((a G u).1.1 (gen G (((B K m ι q p).1 _ (aux_lem_3786 _ (a G u).1).1).1
      (MvPolynomial.funext fun s => ?_)))).elim) H ?_).trans (map_zero _).symm
    · exact (aeval_bind₁ s _ _).trans ((aeval_map_algebraMap K _ _).trans
        (((a G u).2 _ ⟨s, trivial, rfl⟩).trans (map_zero _).symm))
    · rintro _ ⟨s, -, rfl⟩
      exact (comp_aeval_apply ι (E κ s) H).symm.trans (by rw [this, map_zero])
  have P0 := (B K m ι q p).2.2.2.1 W
  obtain ⟨l, aux_sym_7933, ⟨x₀, h0, e0⟩, hl⟩ := aux_sym_6342 (b := b) aux_sym_9191 d2 hx ⟨P0.prime, (aux_sym_198 P0).1, fun n => by
    obtain ⟨_, ι', q', e, a, p', -, k⟩ := w n
    have := aux_sym_198 ((B K _ _ _ p').2.2.2.1 W)
    exact ⟨_, this.1, this.2.trans_le a, ((B W _ _ _ P0).1 _ ((aux_sym_10091 W (f.pow n)).mvpoly_eq_lem_14 this.1).1).1
      (MvPolynomial.funext fun s => (aeval_bind₁ s _ _).trans ((congrArg (eval · _) (aux_eq_lem_5997 ι s)).trans
        ((aux_eq_lem_1156 _ _ _).trans (by rw [ev k, on p', map_zero]))))⟩⟩ (on p t)
  obtain ⟨_, ι', q', e, -, p', a, k⟩ := w l
  have e1 : 0 < e := Nat.pos_of_mul_pos_right ((pow_pos f.d_pos l).trans_le a)
  obtain ⟨u, hu⟩ := aux_sym_196 e1 t
  have aux_sym_10871 := fun x' a c => (hl x' a c).elim fun θ d => d.2.1 ▸ aux_sym_110 I B d2 p w p' l e1 (ev k) ht hu θ d.1 d.2.2 (d.2.1 ▸ c)
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := aux_sym_4531 (κ := κ) (aux_decl_194 (W := W) (S := {s | ∃ i, s i = 0}) p fun c s a =>
    a.imp fun i z => by rw [Pi.smul_apply, z, smul_zero])
  have vS : ∀ H : aux_sym_7951 κ 2, (∀ y ∈ aux_sym_283 ι '' {s : Fin 2 → W | ∃ i, s i = 0}, aeval y H = 0) ↔ AuxNs6466 (W := W) (aux_sym_283 ι) H := fun H =>
    Set.forall_mem_image.trans ⟨fun h s i z => h ⟨i, z⟩, fun h s z => z.elim (h s)⟩
  simp only [vS] at aux_sym_7014 aux_sym_619
  obtain ⟨n, hn⟩ := aux_lem_241 I B d2 p w ht
  refine ⟨l, Z, aux_sym_7933, Finset.nonempty_iff_ne_empty.2 fun z => (f.pow n).aux_sym_3190 (MvPolynomial.funext fun y =>
    (aux_sym_619 y (by simp [z]) _ hn).trans (map_zero _).symm), aux_sym_7014, fun y => ⟨fun h G a => ?_, fun h G a => ?_⟩⟩
  · obtain ⟨j, aux_sym_7167, -, aux_sym_725⟩ := aux_sym_10871 x₀ h0 e0
    exact ((f.pow l).aeval_eq_lem_87 y G).symm.trans (aux_sym_619 y h _ ((aux_sym_725 _).1 fun s i z => by
      rw [aux_sym_328.aeval_eq_lem_87, aux_sym_7167]; exact (aux_sym_7014 G a).2 _ i (by rw [Pi.pow_apply, z, zero_pow e1.ne'])))
  have ξ : ∀ s : Fin 2 → W, (E κ s ∘ fun i => aeval (fun k => (X k ^ e : aux_sym_7951 W 1)) (ι i)) = aux_sym_283 ι (s ^ e) :=
    fun s => (aeval_eval_eq_lem _ s).trans (congrArg _ (funext fun k => by simp))
  refine aux_decl_16 (f.pow l) (E κ u) _ h0 (e0.trans (hu ▸ ξ u).symm) (E κ '' {s | ∃ i, s i = 0}) G (fun x' c c' => ?_) y
    fun G' c => aux_sym_619 _ h G' fun s i z => ?_
  · obtain ⟨j, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := aux_sym_10871 x' c (c'.trans (hu ▸ ξ u))
    exact ⟨j, aux_eq_lem_1258 (κ := κ) fun s => (eq_of_alg_hom_lem_248 _ _ _).symm.trans ((aux_sym_7167 s).trans (ξ s).symm), aux_sym_4350, Set.forall_mem_image.2 fun s z =>
      (comp_aeval_apply _ _ _).trans (z.elim ((aux_sym_725 G).2 (aux_sym_7014 G a).2 s))⟩
  · obtain ⟨r, rfl⟩ := aux_sym_196 e1 s
    rw [← ξ]
    exact (comp_aeval_apply _ _ _).symm.trans (c _ ⟨r, ⟨i, eq_zero_of_pow_eq_zero z⟩, rfl⟩)

theorem pow (I : auxDef_10987) : auxDef_8840 := fun _ B aux_sym_9191 _ κ K _ _ _ _ _ _ f d2 _ _ b m ι q φ G => by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap κ K).injective
  obtain ⟨W, _, _, _, t, ht⟩ : ∃ (W : Type) (_ : Field W) (_ : IsAlgClosed W) (_ : Algebra K W) (t : Fin 2 → W),
      AlgebraicIndependent K t := ⟨AlgebraicClosure (FractionRing (aux_sym_7951 K 1)), _, inferInstance, inferInstance, _,
    (algebraicIndependent_X _ K).map' (f := IsScalarTower.toAlgHom K (aux_sym_7951 K 1) _) 
      ((algebraMap (FractionRing (aux_sym_7951 K 1)) _).injective.comp (IsFractionRing.injective (aux_sym_7951 K 1) _))⟩
  haveI : CharZero W := charZero_of_injective_algebraMap (algebraMap K W).injective
  letI := ((algebraMap K W).comp (algebraMap κ K)).toAlgebra
  haveI : IsScalarTower κ K W := .of_algebraMap_eq fun _ => rfl
  by_contra h
  obtain ⟨M, ι₀, M0, p, e, w⟩ := aux_lem_415 G.aux_sym_1457 (not_exists.1 h)
  obtain ⟨l, Z, aux_sym_7933, z0, aux_sym_7014, aux_sym_619⟩ := aux_decl_21 I B aux_sym_9191 d2 p w G.gen ht
  have v : ∀ A ∈ Z, ∀ (s : Fin 2 → K) i, s i = 0 → aeval (aux_sym_283 (ι 0) (M *ᵥ s)) A = 0 := fun A a s i z => by
    rw [← e, ← map_eq_zero (algebraMap K W), ← aeval_algebraMap_apply]
    exact (congrArg (aeval · A) (funext fun r => (aeval_algebraMap_apply W s (ι₀ r)).symm)).trans
      ((aux_sym_7014 A a).2 _ i ((congrArg _ z).trans (map_zero _)))
  obtain ⟨c, hc⟩ := G.one l Z aux_sym_7933 z0 (fun A a => (aux_sym_7014 A a).1) aux_sym_619 (M *ᵥ ![1, 0]) (M *ᵥ ![0, 1])
    (fun z => one_ne_zero (congrFun (eq_zero_of_mulVec_eq_zero M0 z) 0)) fun A a => ⟨v A a _ 1 rfl, v A a _ 0 rfl⟩
  rw [← mulVec_smul, ← sub_eq_zero, ← mulVec_sub] at hc
  simpa using congrFun (eq_zero_of_mulVec_eq_zero M0 hc) 1

end
end aux_sym_10004.aux_sym_1448
