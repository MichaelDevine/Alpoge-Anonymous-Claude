import Proofs.NumberField.NumberFieldMatrixFinrank28
import Proofs.Scheme.SchemeNumberFieldMatrixEq5
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P.AuxNs6671
open CategoryTheory AlgebraicGeometry AuxNs1944 Additive
open aux_sym_5167.aux_sym_6953 (AuxNs6036)
open aux_sym_5167.aux_sym_6953.AuxNs6036 (aux_sym_3936)
section
variable {R R' : Type} [Field R] [Field R'] {Y : Scheme} (P : Spec (.of R) ⟶ Y) {U : Y.Opens}
theorem aux_eq_lem_15252 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : aux_sym_3936 P U s = ev P h s := by
  unfold aux_sym_3936
  rw [dif_pos h, scheme_eq_lem_19]
theorem aux_eq_zero_lem_1252 (h : ¬ ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : aux_sym_3936 P U s = 0 := by
  unfold aux_sym_3936
  rw [dif_neg h]
theorem aux_lem_20028 (ψ : R →+* R') (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : aux_sym_3936 (Spec.map (CommRingCat.ofHom ψ) ≫ P) U s = ψ (aux_sym_3936 P U s) := by
  rw [aux_eq_lem_15252 _ ((aux_sym_206 P ψ).2 h), aux_eq_lem_15252 _ h, aux_lem_7174 P ψ h]
theorem aux_iff_lem_801 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : aux_sym_3936 P U s ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s := by
  rw [aux_eq_lem_15252 P h]
  exact aux_lem_19921 P h s
theorem scheme_ring_hom_iff_lem_2 (π : Y ⟶ Spec (.of R')) {m n : ℕ} (σ : Fin m → Γ(Y, U)) (p : (Fin n → Fin m) → R') : ∃ O ≤ U, ∀ (R : Type) [Field R] (e : R' →+* R) (P : Spec (.of R) ⟶ Y),
    P ≫ π = Spec.map (CommRingCat.ofHom e) → ⊤ ≤ P ⁻¹ᵁ U → (∑ w, e (p w) * ∏ s, aux_sym_3936 P U (σ (w s)) ≠ 0 ↔ ⊤ ≤ P ⁻¹ᵁ O) := by
  obtain ⟨κ, hκ⟩ := aux_sym_2745 π U
  refine ⟨Y.basicOpen (∑ w, κ (p w) * ∏ s, σ (w s)), Y.basicOpen_le _, fun R _ e P w h => ?_⟩
  rw [← aux_lem_19921 P h]
  simp only [map_sum, map_mul, map_prod, hκ R e P h w, aux_eq_lem_15252 P h]
end
variable {K : aux_decl_563} {A : AuxNs6036 K} {m : ℕ} (c : AuxNs43 A m) {R : Type} [Field R] {e : K →+* R}
def aux_sym_8367 (P : A.aux_decl_252 e) (j : Fin m) : Fin m → R := fun i => aux_sym_3936 (toMul P).left _ (c.s j i)
theorem aux_sym_62 {P : A.aux_decl_252 e} {j : Fin m} (h : auxDef_76 P (c.U j)) : aux_sym_8367 c P j j = 1 := by
  unfold aux_sym_8367
  rw [c.self, aux_eq_lem_15252 _ h, map_one]
theorem aux_sym_187 {P : A.aux_decl_252 e} {i j : Fin m} (h : auxDef_76 P (c.U i)) (h' : auxDef_76 P (c.U j)) : ∃ a : R, a ≠ 0 ∧ aux_sym_8367 c P j = a • aux_sym_8367 c P i :=
  ⟨aux_sym_8367 c P j i, left_ne_zero_of_mul_eq_one ((c.mul R e P i j j h h').symm.trans (aux_sym_62 c h')), funext fun k => c.mul R e P i j k h h'⟩
theorem aux_lem_15458 {P : A.aux_decl_252 e} {i j : Fin m} (h : auxDef_76 P (c.U j)) (n : aux_sym_8367 c P j i ≠ 0) : auxDef_76 P (c.U i) :=
  mono (toMul P).left ((c.inf i j).ge.trans inf_le_right) ((aux_iff_lem_801 (toMul P).left h (c.s j i)).1 n)
theorem aux_lem_4302 (P : AuxNs243 A) (U : A.toOver.left.Opens) : auxDef_76 (A := A) (i := algebraMap K Q) (up A P) U ↔ auxDef_76 P U := aux_sym_206 (toMul P).left (algebraMap K Q)
theorem aux_lem_13048 {P : AuxNs243 A} {j : Fin m} (h : auxDef_76 P (c.U j)) : aux_sym_8367 (e := algebraMap K Q) c (up A P) j = algebraMap K Q ∘ aux_sym_8367 c P j :=
  funext fun i => aux_lem_20028 (toMul P).left (algebraMap K Q) h (c.s j i)
theorem aux_lem_8408 (s : AuxNs181 K) (P : AuxStruct92 A) (U : A.toOver.left.Opens) : auxDef_76 (A := A) (i := algebraMap K Q) (s • P : AuxStruct92 A) U ↔ auxDef_76 (A := A) (i := algebraMap K Q) P U :=
  aux_sym_206 P.aux_decl_92 (s.1 : Q →+* Q)
theorem alg_hom_eq_lem_96 (s : AuxNs181 K) {P : AuxStruct92 A} {j : Fin m} (h : auxDef_76 (A := A) (i := algebraMap K Q) P (c.U j)) :
    aux_sym_8367 (e := algebraMap K Q) c (s • P : AuxStruct92 A) j = s.1 ∘ aux_sym_8367 (e := algebraMap K Q) c P j :=
  funext fun i => aux_lem_20028 P.aux_decl_92 (s.1 : Q →+* Q) h (c.s j i)
theorem inj {P P' : A.aux_decl_252 e} {i j : Fin m} (h : auxDef_76 P (c.U i)) (h' : auxDef_76 P' (c.U j)) {a : R} (q : aux_sym_8367 c P i = a • aux_sym_8367 c P' j) : P = P' := by
  have u := aux_lem_15458 c h' (right_ne_zero_of_mul_eq_one ((congrFun q i).symm.trans (aux_sym_62 c h)))
  obtain ⟨b, -, r⟩ := aux_sym_187 c u h'
  rw [r, smul_smul] at q
  have t := congrFun q i
  rw [Pi.smul_apply, aux_sym_62 c h, aux_sym_62 c u, smul_eq_mul, mul_one] at t
  rw [← t, one_smul] at q
  exact c.inj R e P P' i h u (congrFun q)
theorem aux_sym_198 (j : Fin m) {n : ℕ} (p : (Fin n → Fin m) → K) : ∃ O ≤ c.U j, ∀ (R : Type) [Field R] (e : K →+* R) (P : A.aux_decl_252 e), auxDef_76 P (c.U j) →
    (∑ w, e (p w) * ∏ s, aux_sym_8367 c P j (w s) ≠ 0 ↔ auxDef_76 P O) := by
  obtain ⟨O, l, h⟩ := scheme_ring_hom_iff_lem_2 A.toOver.hom (c.s j) p
  exact ⟨O, l, fun R _ e P => h R e (toMul P).left (Over.w (toMul P))⟩
end aux_sym_3085.P.AuxNs6671

open aux_sym_3085.P.AuxNs6671 in
theorem aux_sym_3085.P.aux_sym_1184 (he : aux_sym_3085.auxDef_260) : aux_sym_3085.auxDef_13933 := by
  intro K _ A m c
  refine ⟨?_, fun P P' q => ?_, fun y hy => ?_⟩
  · choose j hj using fun P : AuxStruct92 A => aux_sym_5928 P.aux_decl_92 c.cover
    exact ⟨fun P => aux_sym_8367 (e := algebraMap K Q) c P (j P), fun P => ⟨j P, hj P, rfl⟩⟩
  · obtain ⟨j, h⟩ : ∃ j, auxDef_76 P (c.U j) := aux_sym_5928 (Additive.toMul P).left c.cover
    have h' : auxDef_76 P' (c.U j) := (aux_lem_4302 P' _).1 ((congrArg (fun Z : AuxStruct92 A => auxDef_76 (A := A) (i := algebraMap K Q) Z (c.U j)) q).mp ((aux_lem_4302 P _).2 h))
    have := (aux_lem_13048 c h).symm.trans ((congrArg (fun Z : AuxStruct92 A => aux_sym_8367 (e := algebraMap K Q) c Z j) q).trans (aux_lem_13048 c h'))
    exact c.inj _ _ P P' j h h' fun i => (algebraMap K Q).injective (congrFun this i)
  replace hy : ∀ P : AuxStruct92 A, ∃ j, auxDef_76 (A := A) (i := algebraMap K Q) P (c.U j) ∧ y P = aux_sym_8367 (e := algebraMap K Q) c P j := hy
  choose j aux_sym_4182 aux_sym_7117 using hy
  refine ⟨fun P z => one_ne_zero ((AuxNs6671.aux_sym_62 c (aux_sym_4182 P)).symm.trans (congrFun ((aux_sym_7117 P).symm.trans z) _)), fun P P' ⟨a, _, q⟩ => ?_, fun s P => ?_, fun P => ?_,
    fun S hS P n p h => ?_⟩
  · exact inj c (aux_sym_4182 P) (aux_sym_4182 P') ((aux_sym_7117 P).symm.trans (q.trans (congrArg (a • ·) (aux_sym_7117 P'))))
  · obtain ⟨a, a0, q⟩ := aux_sym_187 c ((aux_lem_8408 s P _).2 (aux_sym_4182 P)) (aux_sym_4182 (s • P))
    exact ⟨a, a0, (aux_sym_7117 _).trans (q.trans (congrArg (a • ·) ((alg_hom_eq_lem_96 c s (aux_sym_4182 P)).trans (congrArg (s.1 ∘ ·) (aux_sym_7117 P).symm))))⟩
  · have h := (aux_lem_4302 P _).1 (aux_sym_4182 (up A P))
    have e1 : y (up A P) = algebraMap K Q ∘ aux_sym_8367 c P (j (up A P)) := (aux_sym_7117 _).trans (aux_lem_13048 c h)
    have e2 := aux_decl_213 (aux_sym_8367 c P) (j (up A P)) fun i => (em (auxDef_76 P (c.U i))).elim (fun u => .inr (aux_sym_187 c h u))
      fun u => .inl (funext fun k => aux_eq_zero_lem_1252 (Additive.toMul P).left u (c.s i k))
    rw [e1, he, ← e2]
    unfold AuxNs43.aux_decl_136 aux_sym_8367
    first | rfl | congr!
  · refine aux_decl_453 (K := K) p _ fun φ => by_contra fun z => ?_
    rw [aux_sym_7117] at z
    obtain ⟨O, l, hO⟩ := aux_sym_198 c (j P) fun w => φ (p w)
    obtain ⟨a, aux_sym_6180, aux_sym_7411⟩ := hS O (aux_nonempty_lem P.aux_decl_92 ((hO Q (algebraMap K Q) P (aux_sym_4182 P)).1 z))
    have aux_sym_10368 : auxDef_76 a (c.U (j P)) := mono (Additive.toMul a).left l aux_sym_7411
    obtain ⟨t, t0, q⟩ := aux_sym_187 c ((aux_lem_4302 a _).2 aux_sym_10368) (aux_sym_4182 (up A a))
    have e1 : y (up A a) = t • (algebraMap K Q ∘ aux_sym_8367 c a (j P)) := (aux_sym_7117 _).trans (q.trans (congrArg (t • ·) (aux_lem_13048 c aux_sym_10368)))
    have := h _ ⟨a, aux_sym_6180, rfl⟩
    rw [e1] at this
    exact (hO K (RingHom.id K) a aux_sym_10368).2 aux_sym_7411 (aux_decl_365 p t0 this φ)
