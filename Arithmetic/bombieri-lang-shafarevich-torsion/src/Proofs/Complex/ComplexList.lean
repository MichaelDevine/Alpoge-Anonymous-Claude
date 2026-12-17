import Proofs.MvPolynomial.MvpolyComplexComputable4
import Proofs.Polynomial.PolyCoeffEval
set_option autoImplicit false
noncomputable section
namespace aux_sym_4970.AuxNs4223
open AuxNs1903
section
variable {Γ : List aux_sym_8519} {a b c d : aux_sym_8519}
def T (Γ : List aux_sym_8519) (s : aux_sym_8519) := {t : ∀ M : aux_sym_6412, aux_sym_6649 M Γ → M.T s // aux_sym_2464 Γ s t}
def F (Γ : List aux_sym_8519) := {φ : ∀ M : aux_sym_6412, aux_sym_6649 M Γ → Prop // aux_sym_4950 Γ φ}
def aux_decl_40 : T (a :: Γ) a := ⟨_, .hd Γ a⟩
def aux_decl_395 : T (b :: a :: Γ) a := ⟨_, .aux_sym_4070 b (.hd Γ a)⟩
def aux_decl_397 : T (c :: b :: a :: Γ) a := ⟨_, .aux_sym_4070 c (.aux_sym_4070 b (.hd Γ a))⟩
def aux_sym_1771 (a : aux_sym_8519) (x : aux_sym_10005 a) : T Γ a := ⟨_, .aux_sym_1771 Γ a x⟩
def AuxNs283 (a b c : aux_sym_8519) (f : aux_sym_10005 a → aux_sym_10005 b → aux_sym_10005 c) (t : T Γ a) (u : T Γ b) : T Γ c := ⟨_, .ap f t.2 u.2⟩
def eq (t u : T Γ a) : F Γ := ⟨_, .eq t.2 u.2⟩
def F.aux_decl_246 (φ : F Γ) : F Γ := ⟨_, φ.2.not⟩
def F.aux_decl_400 (φ ψ : F Γ) : F Γ := ⟨_, φ.2.and ψ.2⟩
def all (a : aux_sym_8519) (φ : F (a :: Γ)) : F Γ := ⟨_, φ.2.all⟩
def ad : T Γ .k → T Γ .k → T Γ .k := AuxNs283 .k .k .k (· + ·)
def aux_sym_2765 : T Γ .k → T Γ .k → T Γ .k := AuxNs283 .k .k .k (· * ·)
def aux_sym_6568 (t : T Γ .k) : T Γ .k := AuxNs283 .k .k .k (fun x _ => -x) t t
def aux_sym_1850 (t : T Γ .k) : T Γ .k := AuxNs283 .k .k .k (fun x _ => x⁻¹) t t
def aux_decl_63 : T Γ .k := aux_sym_1771 .k (0 : ℂ)
def aux_sym_7014 : T Γ .k := aux_sym_1771 .k (1 : ℂ)
def aux_decl_457 : T Γ .n := aux_sym_1771 .n (0 : ℕ)
def aux_sym_43 (t : T Γ .n) : T Γ .n := AuxNs283 .n .n .n (fun a _ : ℕ => a + 1) t t
def aux_sym_2745 (t : T Γ .n) : T Γ .k := AuxNs283 .n .n .k (fun a _ : ℕ => (a : ℂ)) t t
def aux_sym_261 : T Γ .e → T Γ .n → T Γ .k := AuxNs283 .e .n .k fun e i => e i
def aux_decl_458 : T Γ .k → T Γ .e → T Γ .e := AuxNs283 .k .e .e fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)
def complexDef : T Γ .e → T Γ .k → T Γ .e := AuxNs283 .e .k .e fun (e : E) (x : ℂ) => aux_sym_228 e x
end
def auxDef_3392 : F [] := all .k (all .k (all .k ((eq (ad (ad aux_decl_397 aux_decl_395) aux_decl_40) (ad aux_decl_397 (ad aux_decl_395 aux_decl_40))).aux_decl_400 ((eq (ad aux_decl_63 aux_decl_40) aux_decl_40).aux_decl_400 ((eq (ad (aux_sym_6568 aux_decl_40) aux_decl_40) aux_decl_63).aux_decl_400
  ((eq (aux_sym_2765 (aux_sym_2765 aux_decl_397 aux_decl_395) aux_decl_40) (aux_sym_2765 aux_decl_397 (aux_sym_2765 aux_decl_395 aux_decl_40))).aux_decl_400 ((eq (aux_sym_2765 aux_decl_395 aux_decl_40) (aux_sym_2765 aux_decl_40 aux_decl_395)).aux_decl_400 ((eq (aux_sym_2765 aux_sym_7014 aux_decl_40) aux_decl_40).aux_decl_400 (((eq aux_decl_40 aux_decl_63).aux_decl_246.aux_decl_400 (eq (aux_sym_2765 aux_decl_40 (aux_sym_1850 aux_decl_40)) aux_sym_7014).aux_decl_246).aux_decl_246.aux_decl_400
    ((eq (aux_sym_1850 aux_decl_63) aux_decl_63).aux_decl_400 ((eq (aux_sym_2765 aux_decl_397 (ad aux_decl_395 aux_decl_40)) (ad (aux_sym_2765 aux_decl_397 aux_decl_395) (aux_sym_2765 aux_decl_397 aux_decl_40))).aux_decl_400 (eq aux_decl_63 aux_sym_7014).aux_decl_246)))))))))))
def auxDef_453 : F [] := all .k (all .e (all .n ((eq (aux_sym_2745 aux_decl_457) aux_decl_63).aux_decl_400 (((eq (aux_sym_2745 (aux_sym_43 aux_decl_40)) (ad (aux_sym_2745 aux_decl_40) aux_sym_7014)).aux_decl_400 (eq (aux_sym_2745 (aux_sym_43 aux_decl_40)) aux_decl_63).aux_decl_246).aux_decl_400
  ((eq (aux_sym_261 (aux_decl_458 aux_decl_397 aux_decl_395) aux_decl_457) aux_decl_397).aux_decl_400 ((eq (aux_sym_261 (aux_decl_458 aux_decl_397 aux_decl_395) (aux_sym_43 aux_decl_40)) (aux_sym_261 aux_decl_395 aux_decl_40)).aux_decl_400 ((eq (aux_sym_261 (complexDef aux_decl_395 aux_decl_397) aux_decl_457) aux_sym_7014).aux_decl_400
    ((eq (aux_sym_261 (complexDef aux_decl_395 aux_decl_397) (aux_sym_43 aux_decl_40)) (ad (aux_sym_2765 (aux_sym_261 (complexDef aux_decl_395 aux_decl_397) aux_decl_40) aux_decl_397) (aux_sym_261 aux_decl_395 aux_decl_40))).aux_decl_400 (all .k (eq (aux_sym_261 (complexDef aux_decl_397 aux_decl_40) (aux_sym_43 aux_decl_395)) aux_decl_63).aux_decl_246).aux_decl_246))))))))
theorem aux_sym_4696 : auxDef_9620 := by
  refine ⟨_, (auxDef_3392.aux_decl_400 auxDef_453).2, ⟨fun x y z : ℂ => ⟨add_assoc x y z, zero_add z, neg_add_cancel z, mul_assoc x y z, mul_comm y z, one_mul z,
    fun h => h.2 (mul_inv_cancel₀ (a := z) h.1), inv_zero (G₀ := ℂ), mul_add x y z, zero_ne_one (α := ℂ)⟩, fun (x : ℂ) (e : E) (n : ℕ) => ⟨Nat.cast_zero (R := ℂ),
      ⟨Nat.cast_succ (R := ℂ) n, Nat.cast_ne_zero (R := ℂ).2 n.succ_ne_zero⟩, rfl, rfl, rfl, rfl, fun h => (aux_sym_196 e n).elim h⟩⟩, fun M ⟨h1, h2⟩ => ?_⟩
  let o := M.aux_sym_1771 (a := .k) (0 : ℂ)
  let e₀ := M.aux_sym_1771 (a := .e) (0 : E)
  have aux_sym_6786 : ∀ a, aux_sym_225 M (a + 1) = M.ap (a := .n) (b := .n) (c := .n) (fun a _ : ℕ => a + 1) (aux_sym_225 M a) (aux_sym_225 M a) := fun a => Function.iterate_succ_apply' _ a _
  have co : ∀ (m : ℕ) (v : ℕ → M.T .k), ∃ e, ∀ i < m, aux_sym_2124 M e i = v i := fun m => by
    induction m with
    | zero => exact fun _ => ⟨e₀, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro v
      obtain ⟨e, he⟩ := ih fun i => v (i + 1)
      refine ⟨M.ap (a := .k) (b := .e) (c := .e) (fun (x : ℂ) (e : E) (n : ℕ) => (Nat.casesOn n x e : ℂ)) (v 0) e, fun i l => ?_⟩
      cases i with
      | zero => exact (h2 (v 0) e (aux_sym_225 M 0)).2.2.1
      | succ i =>
        rw [aux_sym_2124, aux_sym_6786]
        exact Eq.trans (h2 (v 0) e (aux_sym_225 M i)).2.2.2.1 (he i (Nat.lt_of_succ_lt_succ l))
  let K : Field (M.T .k) := @Field.ofMinimalAxioms _ ⟨M.ap (a := .k) (b := .k) (c := .k) (· + ·)⟩ ⟨M.ap (a := .k) (b := .k) (c := .k) (· * ·)⟩
    ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => -x) x x⟩ ⟨fun x => M.ap (a := .k) (b := .k) (c := .k) (fun x _ => x⁻¹) x x⟩ ⟨o⟩ ⟨M.aux_sym_1771 (a := .k) (1 : ℂ)⟩
    (fun x y z => (h1 x y z).1) (fun x => (h1 o o x).2.1) (fun x => (h1 o o x).2.2.1) (fun x y z => (h1 x y z).2.2.2.1) (fun x y => (h1 o x y).2.2.2.2.1)
    (fun x => (h1 o o x).2.2.2.2.2.1) (fun x n => by_contra fun q => (h1 o o x).2.2.2.2.2.2.1 ⟨n, q⟩) (h1 o o o).2.2.2.2.2.2.2.1
    (fun x y z => (h1 x y z).2.2.2.2.2.2.2.2.1) ⟨_, _, (h1 o o o).2.2.2.2.2.2.2.2.2⟩
  refine ⟨⟨K, ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩, aux_decl_184 fun v n => ?_, aux_lem_25023 (fun n => M.ap (a := .n) (b := .n) (c := .k) (fun a _ : ℕ => (a : ℂ)) (aux_sym_225 M n) (aux_sym_225 M n))
    (h2 o e₀ (aux_sym_225 M 0)).1 fun n => ?_⟩, fun v m => co m v⟩
  · obtain ⟨e, he⟩ := co (n + 1) v
    obtain ⟨x, hx⟩ := not_forall_not.1 (h2 o e (aux_sym_225 M n)).2.2.2.2.2.2
    have : ∀ n, aux_sym_228 (aux_sym_2124 M e) x n = aux_sym_2124 M (M.ap (a := .e) (b := .k) (c := .e) (fun (e : E) (x : ℂ) => aux_sym_228 e x) e x) n := fun n => by
      induction n with
      | zero => exact Eq.symm (h2 x e (aux_sym_225 M 0)).2.2.2.2.1
      | succ n ih =>
        rw [aux_sym_228, ih, aux_sym_2124.eq_1 M _ (n + 1), aux_sym_6786]
        exact Eq.symm (h2 x e (aux_sym_225 M n)).2.2.2.2.2.1
    refine ⟨aux_sym_2124 M e, x, he, ?_⟩
    rw [this, aux_sym_2124, aux_sym_6786]
    exact hx
  · simp only [aux_sym_6786]
    exact (h2 o e₀ (aux_sym_225 M n)).2.1
end aux_sym_4970.AuxNs4223
