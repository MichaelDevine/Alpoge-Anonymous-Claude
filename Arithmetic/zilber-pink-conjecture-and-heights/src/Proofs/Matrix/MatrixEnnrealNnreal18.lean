module

public import Proofs.Matrix.MatrixEnnrealNnreal20

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5675
open AuxStruct26.Sub

variable {r₀ : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} {I I' : Finset auxDef_9505} (w : MatrixFinsetStruct r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  [Fintype μ']

theorem aux_sym_10935 : AuxNs2455 w.A.r w.B.r w.r := w.mul

theorem aux_sym_3814 {u : w.A.C} (hu : AuxNs4464 w.A u) (u' : w.B.C) :
    w.r.matrixOptionDef_3 (u, u') (w.A.pc aux_sym_1917.aux_sym_256, u') := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [aux_lem_2388 _, w.aux_sym_3814 x b u' hx hs]

theorem aux_sym_6785 (u : w.A.C) {u' : w.B.C} (hu : AuxNs4464 w.B u') :
    w.r.matrixOptionDef_3 (u, u') (u, w.B.pc aux_sym_1917.aux_sym_256) := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [aux_lem_2388 _, w.aux_sym_6785 x b u hx hs]

theorem aux_sym_5770 {τ : w.A.R} (hτ : auxDef_477 w.A τ) (τ' : w.B.R) :
    w.r.AuxNs1667 (τ, τ') (w.A.pr aux_sym_1917.aux_sym_256, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [aux_lem_26971 _, w.aux_sym_5770 x b τ' hx hs]

theorem aux_sym_9144 (τ : w.A.R) {τ' : w.B.R} (hτ : auxDef_477 w.B τ') :
    w.r.AuxNs1667 (τ, τ') (τ, w.B.pr aux_sym_1917.aux_sym_256) := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [aux_lem_26971 _, w.aux_sym_9144 x b τ hx hs]

theorem matrix_eq_of_finset_lem {I : Finset auxDef_9505} (F : MatrixExpFinsetStruct r₀ I) :
    F.r.N (aux_sym_5807 0 fun _ => F.pr aux_sym_1917.aux_sym_256) (aux_sym_5807 0 fun _ => F.pc aux_sym_1917.aux_sym_256)
      (1 : Matrix Unit Unit ℚ) = 1 := by
  simpa using card_lem_29 F Unit

theorem aux_lem_24292 :
    AuxNs79 w.A w.r (fun u => (u, w.B.pc aux_sym_1917.aux_sym_256)) fun τ => (τ, w.B.pr aux_sym_1917.aux_sym_256) := by
  refine ⟨w.aux_sym_595, fun b a m => ?_, fun u hu => aux_sym_3814 w hu _, fun τ hτ => aux_sym_5770 w hτ _⟩
  have h := w.mul b a m (aux_sym_5807 0 fun _ : Unit => w.B.pr aux_sym_1917.aux_sym_256)
    (aux_sym_5807 0 fun _ => w.B.pc aux_sym_1917.aux_sym_256) (1 : Matrix Unit Unit ℚ)
  rw [matrix_eq_of_finset_lem, mul_one] at h
  refine .trans ?_ ((AuxNs1445.aux_sym_89 _ _ _ _ (Equiv.prodPUnit _).symm
    (Equiv.prodPUnit _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, aux_sym_5807]

theorem aux_lem_4994 :
    AuxNs79 w.B w.r (fun u => (w.A.pc aux_sym_1917.aux_sym_256, u)) fun τ => (w.A.pr aux_sym_1917.aux_sym_256, τ) := by
  refine ⟨w.aux_sym_595, fun b a m => ?_, fun u hu => aux_sym_6785 w _ hu, fun τ hτ => aux_sym_9144 w _ hτ⟩
  have h := w.mul (aux_sym_5807 0 fun _ : Unit => w.A.pr aux_sym_1917.aux_sym_256) (aux_sym_5807 0 fun _ => w.A.pc aux_sym_1917.aux_sym_256)
    (1 : Matrix Unit Unit ℚ) b a m
  rw [matrix_eq_of_finset_lem, one_mul] at h
  refine .trans ?_ ((AuxNs1445.aux_sym_89 _ _ _ _ (Equiv.punitProd _).symm
    (Equiv.punitProd _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, aux_sym_5807]

variable {w} {ρ : AuxNs2179 w.r}
  (W : AuxNs6111 ρ (w.A.pc aux_sym_1917.aux_sym_256, w.B.pc aux_sym_1917.aux_sym_256) (w.A.pr aux_sym_1917.aux_sym_256, w.B.pr aux_sym_1917.aux_sym_256))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, AuxNs4464 w.A (a i)) (ha' : ∀ i, AuxNs4464 w.B (a' i)) (hb : ∀ k, auxDef_477 w.A (b k))
  (hb' : ∀ k, auxDef_477 w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem aux_lem_4691 : aux_sym_3844.aux_sym_6360 (M := W.N) ((aux_sym_3327 q fun i => aux_sym_4418 W (a i, w.B.pc aux_sym_1917.aux_sym_256)).aux_decl_828
      (aux_sym_6674 p' fun k => aux_decl_255 W (w.A.pr aux_sym_1917.aux_sym_256, b' k))) =
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q fun i => aux_sym_4418 W (a i, w.B.pc aux_sym_1917.aux_sym_256)) *
      aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_6674 p' fun k => aux_decl_255 W (w.A.pr aux_sym_1917.aux_sym_256, b' k)) := by
  classical
  rw [aux_eq_lem_595, matrix_eq_lem_160, matrix_eq_lem_275, aux_lem_8099 (fun i => aux_sym_3814 w (ha i.1) (w.B.pc _))
    (fun k => aux_sym_9144 w (w.A.pr _) (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, (aux_lem_24292 w).aux_sym_2828 W ha, (aux_lem_4994 w).aux_lem_17954 W hb',
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) (fun _ => w.A.pr _) a q b' (fun _ => w.B.pc _) p', card_lem_29 w.B]
  ring

include hb ha' in
theorem aux_lem_10540 : aux_sym_3844.aux_sym_6360 (M := W.N) ((aux_sym_6674 p fun k => aux_decl_255 W (b k, w.B.pr aux_sym_1917.aux_sym_256)).aux_decl_828
      (aux_sym_3327 q' fun i => aux_sym_4418 W (w.A.pc aux_sym_1917.aux_sym_256, a' i))) =
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_6674 p fun k => aux_decl_255 W (b k, w.B.pr aux_sym_1917.aux_sym_256)) *
      aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q' fun i => aux_sym_4418 W (w.A.pc aux_sym_1917.aux_sym_256, a' i)) := by
  classical
  rw [aux_eq_lem_595, matrix_eq_lem_300, matrix_eq_lem_58, inf_comm, aux_lem_8099
    (fun i => aux_sym_6785 w (w.A.pc _) (ha' i.2)) (fun k => aux_sym_5770 w (hb k.1) (w.B.pr _)),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, (aux_lem_24292 w).aux_lem_17954 W hb,
    (aux_lem_4994 w).aux_sym_2828 W ha',
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) b (fun _ => w.A.pc _) p (fun _ => w.B.pr _) a' q', card_lem_29 w.A]
  ring

include ha ha' in
theorem aux_lem_17331 : aux_sym_3844.aux_sym_6360 (M := W.N) ((aux_sym_3327 q fun i => aux_sym_4418 W (a i, w.B.pc aux_sym_1917.aux_sym_256)).aux_decl_828
      (aux_sym_3327 q' fun i => aux_sym_4418 W (w.A.pc aux_sym_1917.aux_sym_256, a' i))) =
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q fun i => aux_sym_4418 W (a i, w.B.pc aux_sym_1917.aux_sym_256)) *
      aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q' fun i => aux_sym_4418 W (w.A.pc aux_sym_1917.aux_sym_256, a' i)) := by
  classical
  have hA : ∀ i : ι × μ', w.r.matrixOptionDef_3 (a i.1, w.B.pc aux_sym_1917.aux_sym_256) _ := fun i => aux_sym_3814 w (ha i.1) _
  have hB : ∀ i : μ × ι', w.r.matrixOptionDef_3 (w.A.pc aux_sym_1917.aux_sym_256, a' i.2) _ := fun i => aux_sym_6785 w _ (ha' i.2)
  have aux_sym_5952 := aux_sym_2828 (a := auxDef_6663 (w.A.pc aux_sym_1917.aux_sym_256) (w.B.pc aux_sym_1917.aux_sym_256) a a' μ μ')
    (by rintro (i | i); exacts [hA i, hB i])
    (Matrix.fromCols (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ q')) W
  have hm := aux_sym_3844.aux_eq_lem_14465
    (aux_sym_3327 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => aux_sym_4418 W (a i.1, w.B.pc aux_sym_1917.aux_sym_256))
    (aux_sym_3327 ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => aux_sym_4418 W (w.A.pc aux_sym_1917.aux_sym_256, a' i.2))
  rw [show (fun i => aux_sym_4418 W (auxDef_6663 (w.A.pc aux_sym_1917.aux_sym_256) (w.B.pc aux_sym_1917.aux_sym_256) a a' μ μ' i)) =
      Sum.elim (fun i : ι × μ' => aux_sym_4418 W (a i.1, w.B.pc aux_sym_1917.aux_sym_256))
        (fun i : μ × ι' => aux_sym_4418 W (w.A.pc aux_sym_1917.aux_sym_256, a' i.2)) from
      funext (by rintro (i | i) <;> rfl), aux_sym_8394, aux_sym_8333 w.aux_sym_595 (aux_sym_10935 w)
      (aux_sym_1332 w.A ha q) (aux_sym_1332 w.B ha' q') (card_lem_29 w.A μ) (card_lem_29 w.B μ')
      (fun i => aux_sym_3814 w (ha i)) fun u j => aux_sym_6785 w u (ha' j)] at aux_sym_5952
  rw [aux_sym_2828 hA _ W, aux_sym_2828 hB _ W,
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    card_lem_29 w.A, card_lem_29 w.B] at hm
  rw [aux_eq_lem_595, matrix_eq_lem_160, matrix_eq_lem_58, (aux_lem_24292 w).aux_sym_2828 W ha, (aux_lem_4994 w).aux_sym_2828 W ha']
  linarith

include hb hb' in
theorem aux_lem_28143 : aux_sym_3844.aux_sym_6360 (M := W.N) ((aux_sym_6674 p fun k => aux_decl_255 W (b k, w.B.pr aux_sym_1917.aux_sym_256)).aux_decl_828
      (aux_sym_6674 p' fun k => aux_decl_255 W (w.A.pr aux_sym_1917.aux_sym_256, b' k))) =
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_6674 p fun k => aux_decl_255 W (b k, w.B.pr aux_sym_1917.aux_sym_256)) *
      aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_6674 p' fun k => aux_decl_255 W (w.A.pr aux_sym_1917.aux_sym_256, b' k)) := by
  classical
  have aux_sym_5952 : ∀ k, w.r.AuxNs1667 (auxDef_6663 (w.A.pr aux_sym_1917.aux_sym_256) (w.B.pr aux_sym_1917.aux_sym_256) b b' μ μ' k)
      (w.A.pr aux_sym_1917.aux_sym_256, w.B.pr aux_sym_1917.aux_sym_256) := by
    rintro (k | k); exacts [aux_sym_5770 w (hb k.1) _, aux_sym_9144 w _ (hb' k.2)]
  rw [aux_eq_lem_595, matrix_eq_lem_300, matrix_eq_lem_275, ← eq_of_matrix_lem_311, show Sum.elim _ _ =
      fun k => aux_decl_255 W (auxDef_6663 (w.A.pr aux_sym_1917.aux_sym_256) (w.B.pr aux_sym_1917.aux_sym_256) b b' μ μ' k) from
      funext (by rintro (k | k) <;> rfl),
    aux_lem_17954 aux_sym_5952, ← Matrix.one_kronecker_one,
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _)
      (fun _ => w.B.pc _) 1,
    matrix_card_lem w.aux_sym_595 (aux_sym_10935 w) (aux_sym_2391 w.A hb p) (aux_sym_2391 w.B hb' p') (card_lem_29 w.A μ)
      (card_lem_29 w.B μ') (fun k => aux_sym_5770 w (hb k)) fun τ k => aux_sym_9144 w τ (hb' k),
    (aux_lem_24292 w).aux_lem_17954 W hb, (aux_lem_4994 w).aux_lem_17954 W hb', card_lem_29 w.A, card_lem_29 w.B]
  ring

theorem aux_eq_lem_7249 {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, auxDef_397 (F := w.A) (fun u => (u, w.B.pc aux_sym_1917.aux_sym_256))
      (fun τ => (τ, w.B.pr aux_sym_1917.aux_sym_256)) W (U i))
    (hU' : ∀ i, auxDef_397 (F := w.B) (fun u => (w.A.pc aux_sym_1917.aux_sym_256, u))
      (fun τ => (w.A.pr aux_sym_1917.aux_sym_256, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = aux_sym_3327 q U) ∨ ∃ p, S = aux_sym_6674 p U)
    (hT : (∃ q, T = aux_sym_3327 q U') ∨ ∃ p, T = aux_sym_6674 p U') :
    aux_sym_3844.aux_sym_6360 (M := W.N) (S.aux_decl_828 T) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := matrix_eq_lem_239 hU q
    obtain ⟨a', q', ha', e'⟩ := matrix_eq_lem_239 hU' q'
    rw [e, e', aux_lem_17331 W ha ha']
  · obtain ⟨a, q, ha, e⟩ := matrix_eq_lem_239 hU q
    obtain ⟨b', p', hb', e'⟩ := matrix_eq_lem_267 hU' p'
    rw [e, e', aux_lem_4691 W ha hb']
  · obtain ⟨b, p, hb, e⟩ := matrix_eq_lem_267 hU p
    obtain ⟨a', q', ha', e'⟩ := matrix_eq_lem_239 hU' q'
    rw [e, e', aux_lem_10540 W ha' hb]
  · obtain ⟨b, p, hb, e⟩ := matrix_eq_lem_267 hU p
    obtain ⟨b', p', hb', e'⟩ := matrix_eq_lem_267 hU' p'
    rw [e, e', aux_lem_28143 W hb hb']

def auxDef_3971 {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def AuxNs1888 (I I' : Finset auxDef_9505) : Type := {p : aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505 // AuxNs2717 I p.1 ∧ AuxNs2717 I' p.2}

def finsetDef_415 (I I' : Finset auxDef_9505) (ρ₀ : AuxNs2179 r₀) :=
  ρ₀.pull (auxDef_3971 fun p : AuxNs1888 I I' => p.1.1.add p.1.2)
    (auxDef_3971 fun p : AuxNs1888 I I' => p.1.1.add p.1.2)

def auxDef_1549 (ρ : AuxNs2179 w.r) :=
  ρ.pull (auxDef_3971 fun p : AuxNs1888 I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (auxDef_3971 fun p : AuxNs1888 I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def AuxNs1888.aux_sym_256 (I I' : Finset auxDef_9505) : AuxNs1888 I I' :=
  ⟨(aux_sym_1917.aux_sym_256, aux_sym_1917.aux_sym_256), of_finset_lem_146 I, of_finset_lem_146 I'⟩

theorem aux_sym_307 (ρ₀ : AuxNs2179 r₀) (ρ : AuxNs2179 w.r) :
    aux_sym_5838 (ρ := finsetDef_415 I I' ρ₀) (ρ' := auxDef_1549 ρ) ⟨AuxNs1888.aux_sym_256 I I', 0⟩ ⟨AuxNs1888.aux_sym_256 I I', 0⟩
      (ρ₀.U ⟨aux_sym_1917.aux_sym_256, 0⟩ ⊔ ρ₀.K ⟨aux_sym_1917.aux_sym_256, 0⟩) (ρ₀.K ⟨aux_sym_1917.aux_sym_256, 0⟩)
      (ρ.U ⟨(w.A.pc aux_sym_1917.aux_sym_256, w.B.pc aux_sym_1917.aux_sym_256), 0⟩ ⊔
        ρ.K ⟨(w.A.pr aux_sym_1917.aux_sym_256, w.B.pr aux_sym_1917.aux_sym_256), 0⟩)
      (ρ.K ⟨(w.A.pr aux_sym_1917.aux_sym_256, w.B.pr aux_sym_1917.aux_sym_256), 0⟩) := by
  have e : aux_sym_1917.aux_sym_256.add aux_sym_1917.aux_sym_256 = aux_sym_1917.aux_sym_256 := (aux_sym_627 _).1
  exact ⟨(congrArg (fun z => ρ₀.U ⟨z, 0⟩ ⊔ ρ₀.K ⟨z, 0⟩) e).symm,
    (congrArg (fun z => ρ₀.K ⟨z, 0⟩) e).symm,
    rfl, rfl, fun b a m => w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m
      (fun k => (b k).c.2) fun i => (a i).c.2⟩

variable {ρ₀ : AuxNs2179 r₀} (m : AuxStruct305 ρ₀)

theorem aux_lem_10662 {x : aux_sym_1917 auxDef_9505} (hx : x.AuxNs423) (γ : ℝ → AuxNs1888 I I') (h₀ : γ 0 = AuxNs1888.aux_sym_256 I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = aux_decl_870 x y) (b : ℝ) :
    aux_sym_7859 (ρ := finsetDef_415 I I' ρ₀) (ρ' := auxDef_1549 ρ) ⟨AuxNs1888.aux_sym_256 I I', 0⟩ m.W W Unit
      ((m.F x).step b)
      (W.read Unit (ρ.aux_sym_23 ⟨(w.A.pr aux_sym_1917.aux_sym_256, w.B.pr aux_sym_1917.aux_sym_256), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have e : (finsetDef_415 I I' ρ₀).aux_sym_23 ⟨AuxNs1888.aux_sym_256 I I', 0⟩ γ 0 b = auxDef_4415 ρ₀ x 0 b := by
    rw [auxDef_4415, ← funext hγ, ← (aux_sym_627 aux_sym_1917.aux_sym_256).1]; rfl
  rw [m.step x hx b, ← e]
  exact aux_sym_5838.aux_sym_23 (ρ := finsetDef_415 I I' ρ₀) (ρ' := auxDef_1549 ρ) (by rw [h₀]; exact aux_sym_307 ρ₀ ρ) b

theorem aux_eq_lem_14969 (h : AuxNs2687 r₀) {S : m.W.N.Sub μ} (hS : AuxNs362 (finsetDef_67 aux_sym_1917.AuxNs423 m.F I) μ S) :
    ∃ S' : W.N.Sub μ, aux_sym_7859 (ρ := finsetDef_415 I I' ρ₀) (ρ' := auxDef_1549 ρ) ⟨AuxNs1888.aux_sym_256 I I', 0⟩
      m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, auxDef_397 (F := w.A) (fun u => (u, w.B.pc aux_sym_1917.aux_sym_256))
          (fun τ => (τ, w.B.pr aux_sym_1917.aux_sym_256)) W (U k)) ∧
        ((∃ q, S' = aux_sym_3327 q U) ∨ ∃ p, S' = aux_sym_6674 p U) := by
  refine (aux_sym_307 ρ₀ ρ).aux_decl_217 (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, aux_lem_10662 W m hx (fun y => ⟨(aux_decl_870 x y, aux_sym_1917.aux_sym_256),
    AuxNs2717.aux_decl_870 ⟨hx, hI⟩ y, of_finset_lem_146 I'⟩) (Subtype.ext (by simp
    [AuxNs1888.aux_sym_256, aux_decl_870])) (fun y => (aux_sym_627 _).1) b,
    (aux_lem_24292 w).aux_lem_26282 W h ⟨hx, hI⟩ b⟩

theorem aux_eq_lem_1135 (h : AuxNs2687 r₀) {T : m.W.N.Sub μ} (hT : AuxNs362 (finsetDef_67 aux_sym_1917.AuxNs423 m.F I') μ T) :
    ∃ T' : W.N.Sub μ, aux_sym_7859 (ρ := finsetDef_415 I I' ρ₀) (ρ' := auxDef_1549 ρ) ⟨AuxNs1888.aux_sym_256 I I', 0⟩
      m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, auxDef_397 (F := w.B) (fun u => (w.A.pc aux_sym_1917.aux_sym_256, u))
          (fun τ => (w.A.pr aux_sym_1917.aux_sym_256, τ)) W (U k)) ∧
        ((∃ q, T' = aux_sym_3327 q U) ∨ ∃ p, T' = aux_sym_6674 p U) := by
  refine (aux_sym_307 ρ₀ ρ).aux_decl_217 (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, aux_lem_10662 W m hx (fun y => ⟨(aux_sym_1917.aux_sym_256, aux_decl_870 x y), of_finset_lem_146 I,
    AuxNs2717.aux_decl_870 ⟨hx, hI⟩ y⟩) (Subtype.ext (by simp
    [AuxNs1888.aux_sym_256, aux_decl_870])) (fun y => (aux_sym_627 _).2) b,
    (aux_lem_4994 w).aux_lem_26282 W h ⟨hx, hI⟩ b⟩

end aux_sym_4249.AuxNs65.AuxNs5675
