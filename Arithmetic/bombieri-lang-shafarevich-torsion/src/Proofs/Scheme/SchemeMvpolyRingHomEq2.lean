import Proofs.NumberField.NumberFieldMatrixFinrankDefs
import Proofs.Scheme.SchemeRingHomAlgHomEq
import Proofs.MvPolynomial.MvpolyMatrixRingHom4
import Proofs.Scheme.SchemeMvpolyIdeal3
import Proofs.Scheme.SchemeIntermediateFieldMvpolyEqZero
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P.aux_sym_384
open CategoryTheory AlgebraicGeometry AuxNs1944 aux_sym_1701 Additive
open aux_sym_5167.aux_sym_6953 (AuxNs6036)
open aux_sym_5167.aux_sym_6953.AuxNs6036 (aux_sym_3936)
theorem aux_sym_8367 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : aux_sym_3936 P U s = AuxNs372.ev P U s := rfl
variable {K : aux_decl_563} {A : AuxNs6036 K} {ι G : Type} (c : AuxStruct9 A.toOver ι)
theorem aux_sym_8914 {R : Type} [Field R] {P : Spec (.of R) ⟶ A.toOver.left} {j : ι} (h : ⊤ ≤ P ⁻¹ᵁ c.U j) : c.aux_sym_6738 P fun i => AuxNs372.ev P (c.U j) (c.t j i) :=
  have o : AuxNs372.ev P (c.U j) (c.t j j) = 1 := by rw [c.one, ← aux_sym_8367, AuxNs6671.aux_eq_lem_15252 P h, map_one]
  ⟨j, h, (congrArg IsUnit o).mpr isUnit_one, fun i => ((congrArg (· * AuxNs372.ev P (c.U j) (c.t j i)) o).trans (one_mul _)).symm⟩
def aux_sym_240 {m : ℕ} (σ : Fin m ≃ ι) : AuxNs43 A m where
  U j := c.U (σ j)
  s j i := c.t (σ j) (σ i)
  cover := (σ.iSup_comp (g := c.U)).trans c.cover
  self _ := c.one _
  inf _ _ := c.inf _ _
  mul R _ _ P i j k h h' := c.mul R (toMul P).left (σ i) (σ j) (σ k) h h'
  inj R _ e P P' j h h' q := by
    have w : (fun i => AuxNs372.ev (toMul P).left (c.U (σ j)) (c.t (σ j) i)) = fun i => AuxNs372.ev (toMul P').left (c.U (σ j)) (c.t (σ j) i) := funext (σ.surjective.forall.2 q)
    exact AuxStruct9.aux_sym_6738.ext (c := c) (e := e) (P := toMul P) (Q := toMul P') (aux_sym_8914 c h) ((congrArg (c.aux_sym_6738 (toMul P').left) w).mpr (aux_sym_8914 c h'))
variable [AddCommGroup G] {x : G → ι → Q} (θ : AuxStruct92 A ≃+ G) (co : ∀ P : AuxStruct92 A, c.aux_sym_6738 P.aux_decl_92 (x (θ P)))
include co
theorem aux_sym_187 {m : ℕ} (σ : Fin m ≃ ι) (y : AuxStruct92 A → Fin m → Q) (hy : AuxNs6671 (aux_sym_240 c σ) y) (P : AuxStruct92 A) : aux_sym_5591 (y P) (x (θ P) ∘ σ) := by
  obtain ⟨j, m, e⟩ := hy P
  have ch := AuxStruct9.aux_sym_6738.aux_sym_7565 (c := c) (co P) (σ j)
  have u := ch.1.1 m
  exact ⟨(x (θ P) (σ j))⁻¹, inv_ne_zero u.ne_zero, e.trans (funext fun i => (eq_inv_mul_iff_mul_eq₀ u.ne_zero).2 (ch.2 u (σ i)).symm)⟩
theorem aux_sym_138 (a : G) (h : aux_sym_9773 K (x a)) : ∃ P, θ (up A P) = a := by
  obtain ⟨y, h_step_42991, r, aux_sym_6612, e⟩ := h
  have h := co (θ.symm a)
  rw [θ.apply_symm_apply] at h
  have h' := (AuxStruct9.aux_sym_6738.smul (c := c) (y := y) h).2 ⟨(Units.mk0 r aux_sym_6612)⁻¹, eq_inv_smul_iff.2 e.symm⟩
  obtain ⟨P, -, w⟩ := AuxStruct9.aux_sym_6738.aux_sym_188 (c := c) (RingHom.id K) (algebraMap K Q) (P := (θ.symm a).hom) (x := fun i => ⟨y i, h_step_42991 i⟩) h'
  exact ⟨ofMul P, θ.eq_symm_apply.1 (AuxNs372.aux_sym_3628.ext w)⟩
theorem den [Fintype ι] (S : Set (AuxNs243 A)) (hS : ∀ b, b ∈ aux_decl_224 x (θ '' (up A '' S))) (O : A.toOver.left.Opens) (n : Nonempty O) : ∃ P ∈ S, auxDef_76 P O := by
  obtain ⟨z, aux_sym_7654⟩ := n
  obtain ⟨j, aux_sym_5621⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge trivial : z ∈ ⨆ j, c.U j)
  obtain ⟨s, le, aux_sym_9445⟩ := (c.aux_sym_3151 j).exists_basicOpen_le (V := O) ⟨z, aux_sym_7654⟩ aux_sym_5621
  obtain ⟨_, ⟨P₀, rfl⟩, sub⟩ := aux_decl_413 (algebraMap K Q) A.toOver Set.univ _ isClosed_univ (A.toOver.left.basicOpen s).2 ⟨z, trivial, aux_sym_9445⟩
  obtain ⟨p, hp⟩ := c.gen j s
  obtain ⟨e, q, hq⟩ := aux_sym_198 (MvPolynomial.map (algebraMap K Q) p) j
  have key : ∀ P : AuxStruct92 A, q ⬝ᵥ aux_sym_176 e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.aux_decl_92 ⁻¹ᵁ A.toOver.left.basicOpen s := fun P => by
    have ch := AuxStruct9.aux_sym_6738.aux_sym_7565 (c := c) (co P) j
    have w : ⊤ ≤ P.aux_decl_92 ⁻¹ᵁ c.U j → (q ⬝ᵥ aux_sym_176 e (x (θ P)) ≠ 0 ↔ ⊤ ≤ P.aux_decl_92 ⁻¹ᵁ A.toOver.left.basicOpen s) := fun m =>
      ((hq _).2 _ (ch.1.1 m).ne_zero (ch.2 (ch.1.1 m))).trans ((Eq.congr_left ((MvPolynomial.eval_map _ _ p).trans (hp Q _ P.hom m).symm)).not.trans
        (isUnit_iff_ne_zero.symm.trans (SchemeMvpolyNs6.aux_iff_lem_1376 m s).symm))
    exact ⟨fun n => (w (ch.1.2 ((hq _).1 n).isUnit)).1 n, fun n => (w (AuxNs6671.mono P.aux_decl_92 (A.toOver.left.basicOpen_le s) n)).2 n⟩
  by_contra h
  refine (key (ofMul P₀)).2 (fun y _ => (sub ⟨y, rfl⟩).2) (hS _ e q ?_)
  rintro _ ⟨_, ⟨P, m, rfl⟩, rfl⟩
  by_contra n
  exact h ⟨P, m, (AuxNs6671.aux_lem_4302 P O).1 (AuxNs6671.mono (up A P).aux_decl_92 le ((key _).1 n))⟩
end aux_sym_3085.P.aux_sym_384

open aux_sym_3085.P.aux_sym_384 in
theorem aux_sym_3085.P.aux_sym_353 : aux_sym_3085.auxDef_5444 := by
  intro k _ ι G _ _ x L aux_sym_1945 iL inj aux_sym_9845 aux_sym_4779 ex
  obtain ⟨_, aux_sym_10448⟩ := aux_sym_47 (L := L) aux_sym_1945.ne aux_sym_1945.add (AuxNs1944.AuxNs181 k) (fun g m p w => m _ (iL p w)) inj fun g m a => ex (.ofRingEquiv (f := g) fun z => m z z.2) a
  obtain ⟨⟨X, g, p, i⟩, c, θ, -, co, -⟩ := aux_sym_1701.AuxNs461.aux_decl_447 (k := k) (x := x) ⟨⟨0⟩, aux_sym_1945.ne, fun a b r e => inj a b ⟨r, fun z => aux_sym_1945.ne a (by rw [e, z, zero_smul]), e⟩, aux_sym_10448,
    fun y n h => (aux_sym_9845 y n h).imp fun a u => u.imp fun _ v => v.2, aux_sym_4779⟩ (aux_sym_8186 (L := L) aux_sym_1945.ne aux_sym_1945.add)
  let A : aux_sym_5167.aux_sym_6953.AuxNs6036 k := ⟨X, g, p, i⟩
  exact ⟨A, aux_sym_240 (A := A) c (Fintype.equivFin ι).symm, θ, (Fintype.equivFin ι).symm, aux_sym_187 (A := A) c θ co _, aux_sym_138 (A := A) c θ co, den (A := A) c θ co⟩
