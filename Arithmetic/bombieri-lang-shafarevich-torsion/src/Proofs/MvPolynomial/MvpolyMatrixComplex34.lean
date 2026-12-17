import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyComplexOption2

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E.aux_sym_10335
open MvPolynomial aux_sym_4970 aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384
section
variable (K : AuxStruct41) (P : mvpolyMatrixDetDef_26) {Γ Δ : AuxStruct232} {V J : Γ.α → Type} [∀ a, aux_decl_845 (V a)] [∀ a, aux_decl_845 (J a)]
  {A B : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ}

theorem aux_lem_8110 (h : aux_sym_3715 Γ A) (e : ∀ a, B a = A a) : aux_sym_3715 Γ B := (funext e : B = A) ▸ h
theorem aux_sym_1009 {σ τ : Type} (f : σ → τ) (p : MvPolynomial σ ℂ) : rename f p = aeval (fun i => (X (f i) : MvPolynomial τ ℂ)) p :=
  DFunLike.congr_fun (algHom_ext fun i => by rw [rename_X, aeval_X] : rename f = aeval fun i => (X (f i) : MvPolynomial τ ℂ)) p
include K in
theorem aux_sym_8905 (h : ∀ Δ σ, aux_sym_328 Γ Δ σ → ∀ j : ∀ b, J (σ b), AuxStruct54 Δ j → aux_sym_3715 Δ fun b => G (σ b) (j b)) : aux_sym_8188 Γ G :=
  h _ _ (aux_lem_409 K Γ J) _ (aux_decl_434 K Γ J)
include K in
theorem aux_decl_77 {σ : Δ.α → Γ.α} (m : aux_sym_328 Γ Δ σ) (h : aux_sym_8188 Γ G) {j : ∀ b, J (σ b)} (hj : AuxStruct54 Δ j) : aux_sym_3715 Δ fun b => G (σ b) (j b) :=
  (aux_sym_5409 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : aux_sym_6522 Γ V)
include P t
theorem aux_sym_4611 {i : ∀ a, V a} (h : AuxStruct54 Γ i) : aux_sym_3715 Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem aux_sym_5202 {F : Γ.α → ℂ} (h : aux_sym_2464 Γ F) : aux_sym_3715 Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem aux_sym_6683 (h : aux_sym_3715 Γ A) (h' : aux_sym_3715 Γ B) : aux_sym_3715 Γ fun a => A a + B a := ((P.1 Γ V t).2.2.1 A B h h').1
variable [∀ a, Fintype (J a)] (t' : aux_sym_6522 Γ J)
include t'
theorem sum_lem_202 (h : aux_sym_8188 Γ G) : aux_sym_3715 Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem aeval_lem_40 (h : aux_sym_8188 Γ G) {f : ∀ a, MvPolynomial (J a) ℂ} (hf : aux_sym_3715 Γ f) : aux_sym_3715 Γ fun a => aeval (G a) (f a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.1 f hf
end

variable (K : AuxStruct41) (P : mvpolyMatrixDetDef_26) {Γ : AuxStruct232} {s N : Γ.α → ℕ} (hs : aux_sym_4937 Γ s) (hN : aux_sym_4937 Γ N)
include K hs hN
theorem aux_sym_3895 : aux_sym_6522 Γ fun a => aux_sym_384 (s a) (N a) := aux_sym_10172 K (aux_sym_7006 K (aux_lem_11114 K hs (aux_sym_2745 1))) (aux_sym_7006 K hN)
include P

theorem of_complex_lem_394 {G : ∀ a, Fin (s a + 1) → aux_sym_123 (N a) ℂ} (hG : aux_sym_8188 Γ G) : aux_sym_3715 Γ fun a => aux_sym_3187 (G a) :=
  (P.1 Γ _ (aux_sym_3895 K hs hN)).2.2.2.1 (fun a => s a + 1) (fun a u => rename (fun i => (u.2, i)) (G a u.1)) (aux_lem_11114 K hs (aux_sym_2745 1))
    (aux_sym_8905 K fun Δ σ m u hu => aux_lem_8110 (aeval_lem_40 P (aux_sym_9633 K m (aux_sym_3895 K hs hN)) (aux_sym_9633 K m (aux_sym_7006 K hN)) (G := fun b i => X ((u b).2, i))
      (aux_sym_8905 K fun _ _ m' _ hi => aux_sym_4611 P (aux_sym_9633 K (aux_decl_406 K m m') (aux_sym_3895 K hs hN)) (aux_sym_2935 K (aux_sym_2382 K m' (aux_sym_8050 K hu).2) hi))
      (aux_decl_77 K m hG (aux_sym_8050 K hu).1)) fun _ => aux_sym_1009 _ _)

attribute [local irreducible] mvpolyMatrixSumDef_6 aux_sym_6299 aux_sym_2944 aux_sym_3715 aux_sym_2464 aux_sym_4950 AuxStruct54 aux_sym_6522
variable {F : ∀ a, aux_sym_6570 (s a) (N a) ℂ} (hF : aux_sym_3715 Γ F)
include hF

theorem of_complex_lem_245 {z : ∀ a, aux_sym_384 (s a) (N a) → ℂ} (hz : aux_sym_3583 Γ z) : aux_sym_3715 Γ fun a => aux_sym_2944 (F a) (z a) := by
  refine aux_lem_8110 (aeval_lem_40 P (aux_sym_7006 K hN) (aux_sym_3895 K hs hN) (G := fun a q => if q.1 = 0 then X q.2 else C (z a q)) (aux_sym_8905 K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [aux_sym_2944]
  have c : aux_sym_4950 Δ fun b => (q b).1 = 0 := aux_decl_314 (aux_sym_10707 K (aux_sym_5884 K (aux_sym_8050 K hq).1) (aux_sym_2745 0)) fun b => by
    rw [Nat.le_zero, Fin.ext_iff]
    rfl
  have t := aux_sym_9633 K m (aux_sym_7006 K hN)
  refine aux_lem_8110 (aux_sym_6683 P t (aux_lem_5593 K (aux_sym_5202 P t ((K.aux_sym_8752.1 Δ _ _ (aux_decl_162 K Δ) (aux_decl_148 K Δ)).2.2.2.2.2 _ c)) (aux_sym_4611 P t (aux_sym_8050 K hq).2))
    (aux_sym_5202 P t ((K.aux_sym_8752.1 Δ _ _ (aux_decl_148 K Δ) (aux_sym_2443 K m hz hq)).2.2.2.2.2 _ c))) fun b => ?_
  split_ifs <;> simp

variable {g : ∀ a, Matrix (Fin (N a)) (Fin (N a)) ℂ} (hg : aux_sym_3583 Γ fun a (u : Fin (N a) × Fin (N a)) => g a u.1 u.2)
include hg

theorem aux_lem_24993 : aux_sym_3715 Γ fun a => aux_sym_6299 (g a) (F a) := by
  refine aux_lem_8110 (aeval_lem_40 P (aux_sym_3895 K hs hN) (aux_sym_3895 K hs hN) (G := fun a q => ∑ j, C (g a q.2 j) * X (q.1, j)) (aux_sym_8905 K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [aux_sym_6299]
  refine sum_lem_202 P (aux_sym_9633 K m (aux_sym_3895 K hs hN)) (aux_sym_9633 K m (aux_sym_7006 K hN)) (G := fun b j => C (g (σ b) (q b).2 j) * X ((q b).1, j))
    (aux_sym_8905 K fun Θ τ m' j hj => ?_)
  have t := aux_sym_9633 K (aux_decl_406 K m m') (aux_sym_3895 K hs hN)
  have a := aux_sym_5202 P t (aux_sym_2443 K (aux_decl_406 K m m') hg (aux_sym_2935 K (aux_sym_2382 K m' (aux_sym_8050 K hq).2) hj))
  have b := aux_sym_4611 P t (aux_sym_2935 K (aux_sym_2382 K m' (aux_sym_8050 K hq).1) hj)
  exact aux_lem_5593 K a b

theorem aux_lem_28428 : aux_sym_3715 Γ fun a => mvpolyMatrixSumDef_6 (g a) (F a) := by
  refine aux_lem_8110 (sum_lem_202 P (aux_sym_3895 K hs hN) (aux_sym_10172 K (aux_sym_3895 K hs hN) (aux_sym_7006 K hN))
    (G := fun a u => C (g a u.1.2 u.2) * (X (u.1.1, u.2) * pderiv u.1 (F a))) (aux_sym_8905 K fun Δ σ m u hu => ?_)) fun a => ?_
  · have t := aux_sym_9633 K m (aux_sym_3895 K hs hN)
    have h1 := (aux_sym_8050 K hu).1
    have a := aux_sym_5202 P t (aux_sym_2443 K m hg (aux_sym_2935 K (aux_sym_8050 K h1).2 (aux_sym_8050 K hu).2))
    have b := aux_sym_4611 P t (aux_sym_2935 K (aux_sym_8050 K h1).1 (aux_sym_8050 K hu).2)
    have c := mvpoly_lem_192 K t (aux_sym_5409 K m hF) h1
    exact aux_lem_5593 K a (aux_lem_5593 K b c)
  · simp only [mvpolyMatrixSumDef_6, Fintype.sum_prod_type]

omit hg in
theorem inj : aux_sym_4950 Γ fun a => ∀ Y, mvpolyMatrixSumDef_6 Y (F a) = 0 → Y = 0 := by
  have t := aux_sym_10172 K (aux_sym_7006 K hN) (aux_sym_7006 K hN)
  refine aux_decl_314 (aux_sym_7835 K t (Φ := fun a y => (∀ x, eval x (mvpolyMatrixSumDef_6 (Matrix.of fun i j => y (i, j)) (F a)) = 0) → ∀ u, y u = 0)
    fun Δ σ m y hy => aux_decl_375 K ?_ ?_) fun a => ⟨fun h y e u => ?_, fun h Y e => ?_⟩
  · have q := aux_lem_28428 K P (aux_sym_4826 K m hs) (aux_sym_4826 K m hN) (F := fun b => F (σ b)) (aux_sym_5409 K m hF) (g := fun b => Matrix.of fun i j => y b (i, j)) hy
    refine aux_sym_7835 K (aux_sym_9633 K m (aux_sym_3895 K hs hN)) (Φ := fun b x => eval x (mvpolyMatrixSumDef_6 (Matrix.of fun i j => y b (i, j)) (F (σ b))) = 0)
      fun Θ τ m' x hx => ?_
    exact eq K (aux_sym_1783 K (aux_sym_9633 K (aux_decl_406 K m m') (aux_sym_3895 K hs hN)) (aux_sym_5409 K m' q) hx) (aux_decl_148 K Θ)
  · exact aux_sym_5436 K (aux_sym_9633 K m t) (Φ := fun b u => y b u = 0) fun Θ τ m' u hu => eq K (aux_sym_2443 K m' hy hu) (aux_decl_148 K Θ)
  · exact congrFun (congrFun (h _ (MvPolynomial.funext fun x => (e x).trans (map_zero _).symm)) u.1) u.2
  · exact Matrix.ext fun i j => h (fun u => Y u.1 u.2) (fun x => (congrArg (eval x) e).trans (map_zero _)) (i, j)
end aux_sym_7646.E.aux_sym_10335

namespace aux_sym_7646.E
theorem aux_lem_10673 : LogStruct8 → mvpolyMatrixDetDef_26 → matrixComplexDef_20 := fun f P _ _ _ hs hN =>
  ⟨fun _ h => aux_sym_10335.of_complex_lem_394 f.toAuxStruct41 P hs hN h, fun _ h => ⟨fun _ g => ⟨aux_sym_10335.aux_lem_24993 f.toAuxStruct41 P hs hN h g, aux_sym_10335.aux_lem_28428 f.toAuxStruct41 P hs hN h g⟩,
    fun _ z => aux_sym_10335.of_complex_lem_245 f.toAuxStruct41 P hs hN h z, aux_sym_10335.inj f.toAuxStruct41 P hs hN h⟩⟩
end aux_sym_7646.E
