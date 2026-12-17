module

public import Proofs.Matrix.MatrixEnnrealNnreal9

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5675
open AuxStruct26.Sub

variable {r₀ : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} {I I' : Finset auxDef_9505} (w : MatrixFinsetStruct r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype μ']

theorem aux_sym_10935 : AuxNs2455 w.A.r w.B.r w.r := w.mul

theorem aux_sym_3814 {u : w.A.C} (hu : AuxNs4464 w.A u) (u' : w.B.C) : w.r.matrixOptionDef_3 (u, u') (w.A.pc aux_sym_1917.aux_sym_256, u') := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [aux_lem_2388 _, w.aux_sym_3814 x b u' hx hσ]

theorem aux_sym_6785 (u : w.A.C) {u' : w.B.C} (hu : AuxNs4464 w.B u') : w.r.matrixOptionDef_3 (u, u') (u, w.B.pc aux_sym_1917.aux_sym_256) := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [aux_lem_2388 _, w.aux_sym_6785 x b u hx hσ]

theorem aux_sym_5770 {τ : w.A.R} (hτ : auxDef_477 w.A τ) (τ' : w.B.R) : w.r.AuxNs1667 (τ, τ') (w.A.pr aux_sym_1917.aux_sym_256, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [aux_lem_26971 _, w.aux_sym_5770 x b τ' hx hσ]

theorem aux_sym_9144 (τ : w.A.R) {τ' : w.B.R} (hτ : auxDef_477 w.B τ') : w.r.AuxNs1667 (τ, τ') (τ, w.B.pr aux_sym_1917.aux_sym_256) := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [aux_lem_26971 _, w.aux_sym_9144 x b τ hx hσ]

theorem matrix_eq_of_finset_lem {I : Finset auxDef_9505} (F : MatrixExpFinsetStruct r₀ I) :
    F.r.N (aux_sym_5807 0 fun _ => F.pr aux_sym_1917.aux_sym_256) (aux_sym_5807 0 fun _ => F.pc aux_sym_1917.aux_sym_256) (1 : Matrix Unit Unit ℚ) = 1 :=
  NNReal.eq (by simpa using card_lem_29 F Unit)

theorem aux_lem_24292 : AuxNs79 w.A w.r (fun u => (u, w.B.pc aux_sym_1917.aux_sym_256)) fun τ => (τ, w.B.pr aux_sym_1917.aux_sym_256) where
  aux_sym_595 := w.aux_sym_595
  aux_sym_8414 {ι κ} _ _ b a m := by
    have h := w.mul b a m (aux_sym_5807 0 fun _ : Unit => w.B.pr aux_sym_1917.aux_sym_256) (aux_sym_5807 0 fun _ : Unit => w.B.pc aux_sym_1917.aux_sym_256) 1
    rw [matrix_eq_of_finset_lem, mul_one,
      ← w.r.aux_sym_89 _ _ _ (Equiv.prodUnique ι Unit).symm (Equiv.prodUnique κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, aux_sym_5807]
    · funext i; simp [Tag.map, Tag.mul, aux_sym_5807]
    · ext k i; simp
  aux_sym_4042 _ hu := aux_sym_3814 w hu _
  aux_sym_9202 _ hτ := aux_sym_5770 w hτ _

theorem aux_lem_4994 : AuxNs79 w.B w.r (fun u => (w.A.pc aux_sym_1917.aux_sym_256, u)) fun τ => (w.A.pr aux_sym_1917.aux_sym_256, τ) where
  aux_sym_595 := w.aux_sym_595
  aux_sym_8414 {ι κ} _ _ b a m := by
    have h := w.mul (aux_sym_5807 0 fun _ : Unit => w.A.pr aux_sym_1917.aux_sym_256) (aux_sym_5807 0 fun _ : Unit => w.A.pc aux_sym_1917.aux_sym_256) 1 b a m
    rw [matrix_eq_of_finset_lem, one_mul,
      ← w.r.aux_sym_89 _ _ _ (Equiv.uniqueProd ι Unit).symm (Equiv.uniqueProd κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, aux_sym_5807]
    · funext i; simp [Tag.map, Tag.mul, aux_sym_5807]
    · ext k i; simp
  aux_sym_4042 _ hu := aux_sym_6785 w _ hu
  aux_sym_9202 _ hτ := aux_sym_9144 w _ hτ

variable {w} {ρ : AuxNs2179 w.r}
  (W : AuxNs6111 ρ (w.A.pc aux_sym_1917.aux_sym_256, w.B.pc aux_sym_1917.aux_sym_256) (w.A.pr aux_sym_1917.aux_sym_256, w.B.pr aux_sym_1917.aux_sym_256))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, AuxNs4464 w.A (a i)) (ha' : ∀ i, AuxNs4464 w.B (a' i)) (hb : ∀ k, auxDef_477 w.A (b k)) (hb' : ∀ k, auxDef_477 w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem aux_lem_4691 : aux_sym_3844.aux_sym_6360 (M := W.N) ((aux_sym_3327 q fun i => aux_sym_4418 W (a i, w.B.pc aux_sym_1917.aux_sym_256)).aux_decl_828
      (aux_sym_6674 p' fun k => aux_decl_255 W (w.A.pr aux_sym_1917.aux_sym_256, b' k))) =
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q fun i => aux_sym_4418 W (a i, w.B.pc aux_sym_1917.aux_sym_256)) *
      aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_6674 p' fun k => aux_decl_255 W (w.A.pr aux_sym_1917.aux_sym_256, b' k)) := by
  classical
  rw [(aux_lem_24292 w).aux_sym_2828 W ha, (aux_lem_4994 w).aux_lem_17954 W hb', aux_eq_lem_595, matrix_eq_lem_160, matrix_eq_lem_275,
    aux_lem_8099 (a := fun i : ι × μ' => (a i.1, w.B.pc aux_sym_1917.aux_sym_256))
      (b := fun k : μ × κ' => (w.A.pr aux_sym_1917.aux_sym_256, b' k.2)) (fun i => aux_sym_3814 w (ha i.1) _)
      (fun k => aux_sym_9144 w _ (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) (fun _ => w.A.pr aux_sym_1917.aux_sym_256) a q (fun _ => w.B.pr aux_sym_1917.aux_sym_256) (fun _ => w.B.pc aux_sym_1917.aux_sym_256) 1,
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) (fun _ => w.A.pr aux_sym_1917.aux_sym_256) a q b' (fun _ => w.B.pc aux_sym_1917.aux_sym_256) p', card_lem_29, mul_sub]

include hb ha' in
theorem aux_lem_10540 : aux_sym_3844.aux_sym_6360 (M := W.N) ((aux_sym_6674 p fun k => aux_decl_255 W (b k, w.B.pr aux_sym_1917.aux_sym_256)).aux_decl_828
      (aux_sym_3327 q' fun i => aux_sym_4418 W (w.A.pc aux_sym_1917.aux_sym_256, a' i))) =
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_6674 p fun k => aux_decl_255 W (b k, w.B.pr aux_sym_1917.aux_sym_256)) *
      aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q' fun i => aux_sym_4418 W (w.A.pc aux_sym_1917.aux_sym_256, a' i)) := by
  classical
  rw [(aux_lem_24292 w).aux_lem_17954 W hb, (aux_lem_4994 w).aux_sym_2828 W ha', aux_eq_lem_595, matrix_eq_lem_300, matrix_eq_lem_58, inf_comm,
    aux_lem_8099 (a := fun i : μ × ι' => (w.A.pc aux_sym_1917.aux_sym_256, a' i.2))
      (b := fun k : κ × μ' => (b k.1, w.B.pr aux_sym_1917.aux_sym_256)) (fun i => aux_sym_6785 w _ (ha' i.2))
      (fun k => aux_sym_5770 w (hb k.1) _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) (fun _ => w.A.pr aux_sym_1917.aux_sym_256) (fun _ => w.A.pc aux_sym_1917.aux_sym_256) 1
      (fun _ => w.B.pr aux_sym_1917.aux_sym_256) a' q',
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) b (fun _ => w.A.pc aux_sym_1917.aux_sym_256) p (fun _ => w.B.pr aux_sym_1917.aux_sym_256) a' q', card_lem_29, sub_mul]

include ha ha' in
theorem aux_lem_17331 : aux_sym_3844.aux_sym_6360 (M := W.N) ((aux_sym_3327 q fun i => aux_sym_4418 W (a i, w.B.pc aux_sym_1917.aux_sym_256)).aux_decl_828
      (aux_sym_3327 q' fun i => aux_sym_4418 W (w.A.pc aux_sym_1917.aux_sym_256, a' i))) =
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q fun i => aux_sym_4418 W (a i, w.B.pc aux_sym_1917.aux_sym_256)) *
      aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_3327 q' fun i => aux_sym_4418 W (w.A.pc aux_sym_1917.aux_sym_256, a' i)) := by
  classical
  rw [(aux_lem_24292 w).aux_sym_2828 W ha, (aux_lem_4994 w).aux_sym_2828 W ha', aux_eq_lem_595, matrix_eq_lem_160, matrix_eq_lem_58]
  have h := aux_sym_3844.aux_eq_lem_14465 (M := W.N)
    (aux_sym_3327 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => aux_sym_4418 W (a i.1, w.B.pc aux_sym_1917.aux_sym_256))
    (aux_sym_3327 ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => aux_sym_4418 W (w.A.pc aux_sym_1917.aux_sym_256, a' i.2))
  have e : (Sum.elim (fun i : ι × μ' => aux_sym_4418 W (a i.1, w.B.pc aux_sym_1917.aux_sym_256))
      fun i : μ × ι' => aux_sym_4418 W (w.A.pc aux_sym_1917.aux_sym_256, a' i.2)) =
      fun i => aux_sym_4418 W (auxDef_6663 (w.A.pc aux_sym_1917.aux_sym_256) (w.B.pc aux_sym_1917.aux_sym_256) a a' μ μ' i) := by
    funext i; cases i <;> rfl
  rw [← aux_sym_8394, e, aux_sym_2828 (by rintro (i | i); exacts [aux_sym_3814 w (ha i.1) _, aux_sym_6785 w _ (ha' i.2)]),
    aux_sym_8333 w.aux_sym_595 (aux_sym_10935 w) (aux_sym_1332 _ ha q) (aux_sym_1332 _ ha' q') (card_lem_29 _ μ) (card_lem_29 _ μ')
      (fun i => aux_sym_3814 w (ha i)) fun u j => aux_sym_6785 w u (ha' j),
    aux_sym_2828 (a := fun i : ι × μ' => (a i.1, w.B.pc aux_sym_1917.aux_sym_256)) fun i => aux_sym_3814 w (ha i.1) _,
    aux_sym_2828 (a := fun i : μ × ι' => (w.A.pc aux_sym_1917.aux_sym_256, a' i.2)) fun i => aux_sym_6785 w _ (ha' i.2),
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) (fun _ => w.A.pr aux_sym_1917.aux_sym_256) a q (fun _ => w.B.pr aux_sym_1917.aux_sym_256) (fun _ => w.B.pc aux_sym_1917.aux_sym_256) 1,
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) (fun _ => w.A.pr aux_sym_1917.aux_sym_256) (fun _ => w.A.pc aux_sym_1917.aux_sym_256) 1
      (fun _ => w.B.pr aux_sym_1917.aux_sym_256) a' q',
    card_lem_29, card_lem_29] at h
  linarith

include hb hb' in
theorem aux_lem_28143 : aux_sym_3844.aux_sym_6360 (M := W.N) ((aux_sym_6674 p fun k => aux_decl_255 W (b k, w.B.pr aux_sym_1917.aux_sym_256)).aux_decl_828
      (aux_sym_6674 p' fun k => aux_decl_255 W (w.A.pr aux_sym_1917.aux_sym_256, b' k))) =
    aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_6674 p fun k => aux_decl_255 W (b k, w.B.pr aux_sym_1917.aux_sym_256)) *
      aux_sym_3844.aux_sym_6360 (M := W.N) (aux_sym_6674 p' fun k => aux_decl_255 W (w.A.pr aux_sym_1917.aux_sym_256, b' k)) := by
  classical
  have e : (Sum.elim (fun k : κ × μ' => aux_decl_255 W (b k.1, w.B.pr aux_sym_1917.aux_sym_256))
      fun k : μ × κ' => aux_decl_255 W (w.A.pr aux_sym_1917.aux_sym_256, b' k.2)) =
      fun k => aux_decl_255 W (auxDef_6663 (w.A.pr aux_sym_1917.aux_sym_256) (w.B.pr aux_sym_1917.aux_sym_256) b b' μ μ' k) := by
    funext k; cases k <;> rfl
  rw [(aux_lem_24292 w).aux_lem_17954 W hb, (aux_lem_4994 w).aux_lem_17954 W hb', aux_eq_lem_595, matrix_eq_lem_300, matrix_eq_lem_275, ← eq_of_matrix_lem_311, e,
    aux_lem_17954 (by rintro (k | k); exacts [aux_sym_5770 w (hb k.1) _, aux_sym_9144 w _ (hb' k.2)]),
    matrix_card_lem w.aux_sym_595 (aux_sym_10935 w) (aux_sym_2391 _ hb p) (aux_sym_2391 _ hb' p') (card_lem_29 _ μ) (card_lem_29 _ μ')
      (fun k => aux_sym_5770 w (hb k)) fun τ k => aux_sym_9144 w τ (hb' k), ← Matrix.one_kronecker_one,
    AuxNs2455.aux_sym_5807 (aux_sym_10935 w) (fun _ => w.A.pr aux_sym_1917.aux_sym_256) (fun _ => w.A.pc aux_sym_1917.aux_sym_256) 1 (fun _ => w.B.pr aux_sym_1917.aux_sym_256)
      (fun _ => w.B.pc aux_sym_1917.aux_sym_256) 1, card_lem_29, card_lem_29]
  ring

theorem aux_eq_lem_7249 {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, auxDef_397 (F := w.A) (fun u => (u, w.B.pc aux_sym_1917.aux_sym_256)) (fun τ => (τ, w.B.pr aux_sym_1917.aux_sym_256)) W (U i))
    (hU' : ∀ i, auxDef_397 (F := w.B) (fun u => (w.A.pc aux_sym_1917.aux_sym_256, u)) (fun τ => (w.A.pr aux_sym_1917.aux_sym_256, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = aux_sym_3327 q U) ∨ ∃ p, S = aux_sym_6674 p U)
    (hT : (∃ q, T = aux_sym_3327 q U') ∨ ∃ p, T = aux_sym_6674 p U') : aux_sym_3844.aux_sym_6360 (M := W.N) (S.aux_decl_828 T) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := matrix_eq_lem_239 hU q
    obtain ⟨a', q', ha', e'⟩ := matrix_eq_lem_239 hU' q'
    rw [e, e']; exact aux_lem_17331 W ha ha' q q'
  · obtain ⟨a, q, ha, e⟩ := matrix_eq_lem_239 hU q
    obtain ⟨b', p', hb', e'⟩ := matrix_eq_lem_267 hU' p'
    rw [e, e']; exact aux_lem_4691 W ha hb' q p'
  · obtain ⟨b, p, hb, e⟩ := matrix_eq_lem_267 hU p
    obtain ⟨a', q', ha', e'⟩ := matrix_eq_lem_239 hU' q'
    rw [e, e']; exact aux_lem_10540 W ha' hb q' p
  · obtain ⟨b, p, hb, e⟩ := matrix_eq_lem_267 hU p
    obtain ⟨b', p', hb', e'⟩ := matrix_eq_lem_267 hU' p'
    rw [e, e']; exact aux_lem_28143 W hb hb' p p'

def auxDef_3971 {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def AuxNs1888 (I I' : Finset auxDef_9505) : Type := {p : aux_sym_1917 auxDef_9505 × aux_sym_1917 auxDef_9505 // AuxNs2717 I p.1 ∧ AuxNs2717 I' p.2}

def finsetDef_415 (I I' : Finset auxDef_9505) (ρ₀ : AuxNs2179 r₀) :=
  ρ₀.pull (auxDef_3971 fun p : AuxNs1888 I I' => p.1.1.add p.1.2) (auxDef_3971 fun p : AuxNs1888 I I' => p.1.1.add p.1.2)

def auxDef_1549 (ρ : AuxNs2179 w.r) :=
  ρ.pull (auxDef_3971 fun p : AuxNs1888 I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (auxDef_3971 fun p : AuxNs1888 I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def AuxNs1888.aux_sym_256 (I I' : Finset auxDef_9505) : AuxNs1888 I I' := ⟨(aux_sym_1917.aux_sym_256, aux_sym_1917.aux_sym_256), of_finset_lem_146 I, of_finset_lem_146 I'⟩

theorem aux_sym_307 (ρ₀ : AuxNs2179 r₀) (ρ : AuxNs2179 w.r) :
    aux_sym_5838 (ρ := finsetDef_415 I I' ρ₀) (ρ' := auxDef_1549 ρ) ⟨AuxNs1888.aux_sym_256 I I', 0⟩ ⟨AuxNs1888.aux_sym_256 I I', 0⟩
      (ρ₀.U ⟨aux_sym_1917.aux_sym_256, 0⟩ ⊔ ρ₀.K ⟨aux_sym_1917.aux_sym_256, 0⟩) (ρ₀.K ⟨aux_sym_1917.aux_sym_256, 0⟩)
      (ρ.U ⟨(w.A.pc aux_sym_1917.aux_sym_256, w.B.pc aux_sym_1917.aux_sym_256), 0⟩ ⊔ ρ.K ⟨(w.A.pr aux_sym_1917.aux_sym_256, w.B.pr aux_sym_1917.aux_sym_256), 0⟩)
      (ρ.K ⟨(w.A.pr aux_sym_1917.aux_sym_256, w.B.pr aux_sym_1917.aux_sym_256), 0⟩) where
  hA := congrArg (fun x => ρ₀.U ⟨x, 0⟩ ⊔ ρ₀.K ⟨x, 0⟩) (aux_sym_627 aux_sym_1917.aux_sym_256).1.symm
  hB := congrArg (fun x => ρ₀.K ⟨x, 0⟩) (aux_sym_627 aux_sym_1917.aux_sym_256).1.symm
  hA' := rfl
  hB' := rfl
  hN b a m := w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m (fun k => (b k).c.2) fun i => (a i).c.2

variable {ρ₀ : AuxNs2179 r₀} (m : AuxStruct305 ρ₀)

theorem aux_lem_10662 {x : aux_sym_1917 auxDef_9505} (hx : x.AuxNs423) (γ : ℝ → AuxNs1888 I I') (h₀ : γ 0 = AuxNs1888.aux_sym_256 I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = aux_decl_870 x y) (b : ℝ) :
    aux_sym_7859 (ρ := finsetDef_415 I I' ρ₀) (ρ' := auxDef_1549 ρ) ⟨AuxNs1888.aux_sym_256 I I', 0⟩ m.W W Unit ((m.F x).step b)
      (W.read Unit (ρ.aux_sym_23 ⟨(w.A.pr aux_sym_1917.aux_sym_256, w.B.pr aux_sym_1917.aux_sym_256), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have L := aux_sym_307 ρ₀ ρ
  rw [← h₀] at L
  have e : (finsetDef_415 I I' ρ₀).aux_sym_23 ⟨γ 0, 0⟩ γ 0 b = auxDef_4415 ρ₀ x 0 b := by
    rw [auxDef_4415, ← funext hγ, ← (aux_sym_627 aux_sym_1917.aux_sym_256).1, h₀]
    rfl
  have h := aux_sym_5838.aux_sym_23 (ρ := finsetDef_415 I I' ρ₀) (ρ' := auxDef_1549 ρ) (W := m.W) (W' := W) (γ := γ) L b
  rw [e, h₀] at h
  rw [m.step x hx]
  exact h

theorem aux_eq_lem_14969 (h : AuxNs2687 r₀) {S : m.W.N.Sub μ} (hS : AuxNs362 (finsetDef_67 aux_sym_1917.AuxNs423 m.F I) μ S) :
    ∃ S' : W.N.Sub μ, aux_sym_7859 (ρ := finsetDef_415 I I' ρ₀) (ρ' := auxDef_1549 ρ) ⟨AuxNs1888.aux_sym_256 I I', 0⟩ m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, auxDef_397 (F := w.A) (fun u => (u, w.B.pc aux_sym_1917.aux_sym_256)) (fun τ => (τ, w.B.pr aux_sym_1917.aux_sym_256)) W (U k)) ∧
        ((∃ q, S' = aux_sym_3327 q U) ∨ ∃ p, S' = aux_sym_6674 p U) := by
  refine aux_sym_5838.aux_decl_217 (ρ := finsetDef_415 I I' ρ₀) (ρ' := auxDef_1549 ρ) (aux_sym_307 ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : AuxNs2717 I x := ⟨hx, hI⟩
  exact ⟨_, aux_lem_10662 W m hx (fun y => ⟨(aux_decl_870 x y, aux_sym_1917.aux_sym_256), hx'.aux_decl_870 y, of_finset_lem_146 I'⟩)
    (Subtype.ext (Prod.ext (ite_eq_left le_rfl) rfl)) (fun y => (aux_sym_627 _).1) b, (aux_lem_24292 w).aux_lem_26282 W h hx' b⟩

theorem aux_eq_lem_1135 (h : AuxNs2687 r₀) {T : m.W.N.Sub μ} (hT : AuxNs362 (finsetDef_67 aux_sym_1917.AuxNs423 m.F I') μ T) :
    ∃ T' : W.N.Sub μ, aux_sym_7859 (ρ := finsetDef_415 I I' ρ₀) (ρ' := auxDef_1549 ρ) ⟨AuxNs1888.aux_sym_256 I I', 0⟩ m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, auxDef_397 (F := w.B) (fun u => (w.A.pc aux_sym_1917.aux_sym_256, u)) (fun τ => (w.A.pr aux_sym_1917.aux_sym_256, τ)) W (U k)) ∧
        ((∃ q, T' = aux_sym_3327 q U) ∨ ∃ p, T' = aux_sym_6674 p U) := by
  refine aux_sym_5838.aux_decl_217 (ρ := finsetDef_415 I I' ρ₀) (ρ' := auxDef_1549 ρ) (aux_sym_307 ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : AuxNs2717 I' x := ⟨hx, hI⟩
  exact ⟨_, aux_lem_10662 W m hx (fun y => ⟨(aux_sym_1917.aux_sym_256, aux_decl_870 x y), of_finset_lem_146 I, hx'.aux_decl_870 y⟩)
    (Subtype.ext (Prod.ext rfl (ite_eq_left le_rfl))) (fun y => (aux_sym_627 _).2) b, (aux_lem_4994 w).aux_lem_26282 W h hx' b⟩

end aux_sym_4249.AuxNs65.AuxNs5675
