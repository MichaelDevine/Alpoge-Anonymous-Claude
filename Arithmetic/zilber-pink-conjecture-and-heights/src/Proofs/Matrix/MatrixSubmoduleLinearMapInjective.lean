import Proofs.Matrix.MatrixSubmoduleLinearMap67
import Proofs.MvPolynomial.MvpolyMatrixSubgroup13
import Proofs.Matrix.MatrixSubmoduleLinIndepEq9

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.B
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.AuxNs2056 AuxNs1671 AuxNs1671.L AuxNs1671.AuxNs6218
open aux_sym_9078 (AuxNs196 aux_sym_3628)
open aux_sym_2832 (aux_sym_10858)
variable {g r j : ℕ} {B : AuxNs6218 g} {B' : AuxNs6218 (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n}
  {b : Fin B.aux_sym_9779.n → AuxNs196 g ℤ} {b' : Fin B'.aux_sym_9779.n → AuxNs196 (g * j) ℤ}

theorem aux_injective_lem_394 {R : Type} : Function.Injective (aux_sym_4729.U.aux_sym_3452 (R := R) e) := fun x y h => funext fun i => funext fun k => by
  simpa only [aux_sym_4729.U.aux_sym_3452, Equiv.symm_apply_apply] using congrFun h (e (i, k))
theorem aux_eq_lem_16636 {R : Type} (z : aux_sym_3583 B'.D.n R) : aux_sym_4729.U.aux_sym_3452 e (fun i k => z (e (i, k))) = z := funext fun k =>
  congrArg z (e.apply_symm_apply k)
theorem aux_sym_2495 {R : Type} {n : ℕ} {B : AuxNs6218 n} {z w : aux_sym_3583 B.E.n R} (h : z ∘ (B.e ∘ .inl) = w ∘ (B.e ∘ .inl))
    (h' : z ∘ (B.e ∘ .inr) = w ∘ (B.e ∘ .inr)) : z = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i
  exacts [congrFun h i, congrFun h' i]
section
variable {R S : Type} [Field R] [CharZero R] [Field S] {x x' : Fin j → aux_sym_3583 B.E.n R} {z z' : aux_sym_3583 B'.E.n R}
variable (e b b') in
def aux_sym_3505 {R : Type} [Field R] (x : Fin j → aux_sym_3583 B.E.n R) (z : aux_sym_3583 B'.E.n R) : Prop :=
  aux_sym_74 R b' (z ∘ (B'.e ∘ .inl)) = aux_decl_11 R j (fun i => aux_sym_74 R b (x i ∘ (B.e ∘ .inl))) ∧
    z ∘ (B'.e ∘ .inr) = aux_sym_4729.U.aux_sym_3452 e fun i => x i ∘ (B.e ∘ .inr)
omit [CharZero R] in
theorem aux_eq_lem_5607 {n g : ℕ} (b : Fin n → AuxNs196 g ℤ) (f : R →+ S) (x : aux_sym_3583 n R) : aux_sym_74 S b (f ∘ x) = (aux_sym_74 R b x).map f := by
  ext p q
  simp only [aux_eq_lem_14167, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm _ (Int.cast _),
    ← zsmul_eq_mul, map_zsmul, Function.comp_apply]
omit [CharZero R] in
theorem aux_sym_3505.map (h : aux_sym_3505 e b b' x z) (f : R →+ S) : aux_sym_3505 e b b' (fun i => f ∘ x i) (f ∘ z) :=
  ⟨(aux_eq_lem_5607 b' f _).trans ((congrArg (Matrix.map · f) h.1).trans ((aux_eq_zero_lem_1666 f.map_zero j _).trans
    (congrArg _ (funext fun _ => (aux_eq_lem_5607 b f _).symm)))), congrArg (f ∘ ·) h.2⟩
variable (m : aux_sym_6412 B.aux_sym_9779 b B.π) (m' : aux_sym_6412 B'.aux_sym_9779 b' B'.π)
include m' in
theorem aux_sym_3505.aux_sym_1952 (h : aux_sym_3505 e b b' x z) (h' : aux_sym_3505 e b b' x z') : z = z' := aux_sym_2495 (m'.aux_sym_9417 (h.1.trans h'.1.symm)) (h.2.trans h'.2.symm)
include m
theorem aux_sym_3505.inj (h : aux_sym_3505 e b b' x z) (h' : aux_sym_3505 e b b' x' z) : x = x' := funext fun i =>
  aux_sym_2495 (m.aux_sym_9417 (congrFun (aux_injective_lem_176 j (h.1.symm.trans h'.1)) i)) (congrFun (aux_injective_lem_394 (h.2.symm.trans h'.2)) i)
include m'
omit [CharZero R] in
theorem aux_sym_3505.aux_sym_1028 (p : aux_sym_4729.U.aux_sym_4191 e) (h : aux_sym_3505 e b b' x z) (h' : aux_sym_3505 e b b' x' z') :
    aux_sym_3505 e b b' (fun i => ad B.E.L R (x i) *ᵥ x' i) (ad B'.E.L R z *ᵥ z') := ⟨by
  rw [aux_sym_6636 B'.aux_sym_10405, m'.aux_sym_1028, h.1, h'.1, ← map_mul, ← map_mul, ← map_sub]
  exact congrArg _ (funext fun i => by rw [aux_sym_6636 B.aux_sym_10405, m.aux_sym_1028]; rfl), by
  rw [aux_lem_3101 B'.aux_sym_10405, h.2, h'.2, p.1]
  exact congrArg _ (funext fun i => (aux_lem_3101 B.aux_sym_10405 _ _ _).symm)⟩
variable (e R) in
theorem aux_exists_lem_231 : ∃ t : (Fin j → aux_sym_3583 B.E.n R) →ₗ[R] aux_sym_3583 B'.E.n R, ∀ x, aux_sym_3505 e b b' x (t x) := by
  choose s hs using fun x : Fin j → aux_sym_3583 B.E.n R => m'.aux_eq_lem_4432 (aux_eq_zero_lem_2077 j (fun i => aux_sym_74 R b (x i ∘ (B.e ∘ .inl))) fun _ => m.aux_sym_2041 _)
  obtain ⟨t, h⟩ : ∃ t : _ → aux_sym_3583 B'.E.n R, ∀ x, aux_sym_3505 e b b' x (t x) :=
    ⟨fun x => aux_sym_297 B'.e (s x) _, fun x => ⟨(congrArg _ (aux_sym_6641 _ _)).trans (hs x), aux_sym_4129 _ _⟩⟩
  refine ⟨⟨⟨t, fun x y => (h _).aux_sym_1952 m' ⟨?_, congrArg₂ (· + ·) (h x).2 (h y).2⟩⟩, fun c x => (h _).aux_sym_1952 m' ⟨?_, congrArg (c • ·) (h x).2⟩⟩, h⟩
  · rw [Pi.add_comp, map_add, (h x).1, (h y).1, ← map_add]
    exact congrArg _ (funext fun i => (map_add _ _ _).symm)
  · refine (map_smul _ c (t x ∘ _)).trans ?_
    rw [(h x).1, ← map_smul]
    exact congrArg _ (funext fun i => (map_smul (aux_sym_74 R b) c (x i ∘ _)).symm)
end
theorem aux_lem_29281 (a : AuxStruct182) (p : aux_sym_4729.U.aux_sym_4191 e) : ∃ q t, aux_sym_2064 (E := B.E) (F := B'.E) q t ∧
    ∀ x : Fin j → B.P r, (∀ i, (x i).1 ∈ aux_sym_10858 g r) → B'.aux_decl_311 (AuxNs5875.aux_sym_3452 e x) = t fun i => B.aux_decl_311 (x i) := by
  obtain ⟨b, -, m⟩ := eq_of_linear_map_lem_29 B.aux_sym_10830
  obtain ⟨b', -, m'⟩ := eq_of_linear_map_lem_29 B'.aux_sym_10830
  obtain ⟨q, hq⟩ := aux_exists_lem_231 e ℚ m m'
  obtain ⟨t, ht⟩ := aux_exists_lem_231 e ℝ m m'
  refine ⟨q, t, ⟨fun x y h => (ht x).inj m (h ▸ ht y), fun x y => ((hq x).aux_sym_1028 m m' p (hq y)).aux_sym_1952 m' (hq _),
    fun x y => ((ht x).aux_sym_1028 m m' p (ht y)).aux_sym_1952 m' (ht _), fun φ x => ((ht x).map φ.toAddMonoidHom).aux_sym_1952 m' (hq _),
    fun x => ((hq x).map (Rat.castHom ℝ).toAddMonoidHom).aux_sym_1952 m' (ht _)⟩, fun x h => aux_sym_3505.aux_sym_1952 m' ⟨?_,
      (aux_sym_4129 _ _).trans (congrArg (aux_sym_4729.U.aux_sym_3452 e) (funext fun i => (aux_sym_4129 (e := B.e) _ (x i).2).symm))⟩ (ht _)⟩
  have c := aux_eq_lem_10365 a h
  rw [m'.aux_sym_822 (aux_sym_2832.aux_sym_358 _) (aux_sym_2832.aux_sym_604.aux_mem_lem_1202 j _ h).2, funext fun i => m.aux_sym_822 (aux_sym_2832.aux_sym_358 _) (h i).2] at c
  simp only [aux_sym_8685, aux_sym_6641]
  exact smul_right_injective _ two_ne_zero (c.trans (map_smul (aux_decl_11 ℝ j) (2 : ℝ) fun i => aux_sym_74 ℝ b (B.π (aux_sym_2832.aux_sym_358 (x i).1))))
theorem aux_eq_lem_15077 {α X : Type} [AddGroup X] (f : α → X) (p : Fin j → α) (i : Fin j) (z : α) :
    ((fun k => f (Function.update p i z k)) - fun k => f (p k)) = Pi.single i (f z - f (p i)) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]

theorem aux_sym_7739 (a : AuxStruct182) (y : AuxStruct44) (d : auxDef_4049) : AuxNs4059 := fun g r j B B' e p => by
  have X : ∀ x : Fin j → B.P r, AuxNs5875.aux_sym_3452 e x ∈ B'.X (r * j) ↔ ∀ i, x i ∈ B.X r := fun x =>
    ⟨fun h i => ⟨aux_lem_2143 j _ h.1 i, (p.2.1 fun i => (x i).2).1 h.2 i⟩, fun h => ⟨aux_sym_2832.aux_sym_604.aux_mem_lem_1202 j _ fun i => (h i).1, (p.2.1 _).2 fun i => (h i).2⟩⟩
  obtain ⟨q, t, L, f⟩ := aux_lem_29281 (r := r) a p
  refine ⟨fun x z h => funext fun i => Prod.ext (congrFun (aux_lem_2235 j (congrArg Prod.fst h)) i) 
      (congrFun (aux_injective_lem_394 (e := e) (a₁ := fun i => (x i).2) (a₂ := fun i => (z i).2) (congrArg Prod.snd h)) i),
    X, ?_, fun l x i o => ?_, fun l x₀ x o w => ?_⟩
  · obtain ⟨𝔨, h⟩ := aux_decl_367 (g := g) (r := r) (j := j) a
    refine ⟨(𝔨, ⊤), fun z => ⟨fun o => ?_, ?_⟩⟩
    · obtain ⟨m, T, u⟩ := (h _).1 o.1
      exact ⟨aux_mem_lem_1638 m o.2.1, fun i => (T i, fun k => z.2 (e (i, k))), Prod.ext u (aux_eq_lem_16636 _)⟩
    · rintro ⟨m, x, rfl⟩
      exact ⟨(h _).2 ⟨m.1, _, rfl⟩, aux_lem_4089 m, fun _ _ _ _ => trivial, aux_lem_29828⟩
  · have m := (X x).1 (aux_mem_lem_1638 o.1.1 o.2.1)
    obtain ⟨𝔨, n, h⟩ := aux_sym_347 a o.1 i
    obtain ⟨k, n', h'⟩ := L.aux_sym_347 (f x (fun i => (m i).1) ▸ o.2) (aux_lem_4089 (m i))
    refine ⟨(𝔨, k), ⟨n, n'⟩, Set.ext fun z => ?_⟩
    have c : ∀ u : ∀ k, Function.update x i z k ∈ B.X r, (aux_sym_2832.aux_sym_8744 z.1 - aux_sym_2832.aux_sym_8744 (x i).1 ∈ aux_sym_2832.aux_sym_13 𝔨 ↔
        aux_sym_2832.aux_sym_8744 (AuxNs5875.aux_sym_3452 e (Function.update x i z)).1 - aux_sym_2832.aux_sym_8744 (AuxNs5875.aux_sym_3452 e x).1 ∈ aux_sym_2832.aux_sym_13 l.1) ∧ (B.aux_decl_311 z - B.aux_decl_311 (x i) ∈ aux_sym_4713 k ↔
        B'.aux_decl_311 (AuxNs5875.aux_sym_3452 e (Function.update x i z)) - B'.aux_decl_311 (AuxNs5875.aux_sym_3452 e x) ∈ aux_sym_4713 l.2) := fun u => ⟨by
      rw [h, ← aux_eq_lem_15077 (fun z : B.P r => aux_sym_2832.aux_sym_8744 z.1), map_sub, ← complex_eq_lem_635 a j _ fun i => (u i).1, ← complex_eq_lem_635 a j _ fun i => (m i).1]; rfl, by
      rw [h', ← aux_eq_lem_15077, map_sub, f _ fun i => (u i).1, f _ fun i => (m i).1]⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have u : ∀ k, Function.update x i z k ∈ B.X r :=
        (Function.forall_update_iff x fun _ z => z ∈ B.X r).2 ⟨aux_mem_lem_1638 v.1.1 v.2.1, fun k _ => m k⟩
      exact ⟨⟨((X _).2 u).1, (c u).1.1 v.1.2⟩, aux_lem_4089 ((X _).2 u), (c u).2.1 v.2.2⟩
    · have u := (X _).1 (aux_mem_lem_1638 v.1.1 v.2.1)
      have s := ((Function.forall_update_iff x fun _ z => z ∈ B.X r).1 u).1
      exact ⟨⟨s.1, (c u).1.2 v.1.2⟩, aux_lem_4089 s, (c u).2.2 v.2.2⟩
  · have s : ∀ r, aux_sym_2832.aux_sym_7288.aux_sym_9860 (⊥ : aux_sym_2832.Sub r) := fun _ S u => (Submodule.mem_bot ℚ).1 u ▸ isSymm_zero
    have n := fun i => ((((aux_sym_10099 a y d g r B).2 l x₀).2 o).2.2.1 _ (w i)).1
    have m := fun i => aux_mem_lem_1638 (n i).1.1 (n i).2.1
    have e1 := up a (T := fun i => (x i).1) (fun i => (n i).1) fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (w i).1.2 (w k).1.2
    have v := fun i => ((aux_eq_lem_16618 a d o).2.1 _ (w i)).2
    have e2 := L.up (fun i => (aux_eq_lem_16618 a d (n i)).1) (fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (v i) (v k)) (f x (fun i => (m i).1) ▸ aux_lem_4089 ((X x).2 m))
    have aux_sym_7858 : ∑ i, aux_sym_2832.aux_sym_5355 (l.1 ⊓ aux_sym_2832.aux_decl_364 (x i).1 ⊓ aux_sym_6 g r) (x i).1 + ∑ i, B.E.aux_sym_5355 (aux_sym_4565 l ⊓ B.E.aux_decl_364 (B.aux_decl_311 (x i))) (B.aux_decl_311 (x i)) ≤
        ∑ i, aux_sym_5355 (l ⊓ aux_sym_2974 ⊥ (x i)) (x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [aux_eq_lem_13396 a (l := l ⊓ aux_sym_2974 ⊥ (x i)) fun A u => o.1.2.1 A u.1, ← aux_lem_18736]
      exact add_le_add le_rfl (aux_le_lem_5708 a d y (s r) (n i))
    rw [aux_eq_lem_12220 a d (s _) ((X x).2 m), aux_lem_18736, f x fun i => (m i).1]
    exact (add_le_add e1 e2).trans (by omega)
end AuxNs5875.B
