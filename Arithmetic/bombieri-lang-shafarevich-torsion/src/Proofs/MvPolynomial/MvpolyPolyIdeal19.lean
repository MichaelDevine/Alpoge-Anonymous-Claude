import Proofs.MvPolynomial.MvpolyRingHomAlgHom22

namespace aux_sym_9224

open aux_sym_9224.K MvPolynomial

theorem eval_of_option_lem {ι : Type} {f g : aux_sym_170}
    (hf : AuxNs111 (fun _ _ _ x => x none = f.eval fun i => x (some i) : aux_sym_9224.K.AuxNs297 ℤ (Option ℕ)))
    (hg : AuxNs111 (fun _ _ _ x => x none = g.eval fun i => x (some i) : aux_sym_9224.K.AuxNs297 ℤ (Option ℕ))) (s : ℕ → ι)
    {Q : ∀ (Ω : Type) [Field Ω], (ι → Ω) → Ω → Ω → Prop}
    (hQ : AuxNs111 (fun Ω _ _ x => Q Ω (fun i => x (.inl i)) (x (.inr true)) (x (.inr false)) :
      aux_sym_9224.K.AuxNs297 ℤ (ι ⊕ Bool))) :
    AuxNs111 (fun Ω _ _ x => Q Ω x (f.eval fun i => x (s i)) (g.eval fun i => x (s i)) : aux_sym_9224.K.AuxNs297 ℤ ι) :=
  (AuxNs111.ex (P := fun Ω _ _ x (y : Bool → Ω) => (y true = f.eval fun i => x (s i)) ∧
      (y false = g.eval fun i => x (s i)) ∧ Q Ω x (y true) (y false))
    ((hf.aux_sym_89 fun o => o.elim (.inr true) fun i => .inl (s i)).aux_decl_400
      ((hg.aux_sym_89 fun o => o.elim (.inr false) fun i => .inl (s i)).aux_decl_400 hQ))).congr
    fun _ _ _ _ _ => ⟨fun ⟨_, a, b, c⟩ => a ▸ b ▸ c, fun c => ⟨fun t => cond t _ _, rfl, rfl, c⟩⟩

theorem option_eval_eq_lem (t : aux_sym_170) :
    AuxNs111 (fun _ _ _ x => x none = t.eval fun i => x (some i) : aux_sym_9224.K.AuxNs297 ℤ (Option ℕ)) := by
  induction t with
  | var i => exact (AuxNs111.eq (X none) (X (some i))).congr fun _ _ _ _ _ => by simp [aux_sym_170.eval]
  | nat n => exact (AuxNs111.eq (X none) n).congr fun _ _ _ _ _ => by simp [aux_sym_170.eval]
  | add a b ha hb =>
    exact eval_of_option_lem ha hb some (Q := fun _ _ x y z => x none = y + z)
      ((AuxNs111.eq (X (.inl none)) (X (.inr true) + X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | mul a b ha hb =>
    exact eval_of_option_lem ha hb some (Q := fun _ _ x y z => x none = y * z)
      ((AuxNs111.eq (X (.inl none)) (X (.inr true) * X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | neg a ha =>
    exact eval_of_option_lem ha ha some (Q := fun _ _ x y _ => x none = -y)
      ((AuxNs111.eq (X (.inl none)) (-X (.inr true))).congr fun _ _ _ _ _ => by simp)
  | inv a ha =>
    refine eval_of_option_lem ha ha some (Q := fun _ _ x y _ => x none = y⁻¹)
      (((AuxNs111.eq (X (.inl none) * X (.inr true)) 1).aux_lem_284 ((AuxNs111.eq (X (.inl none)) 0).aux_decl_400
        (AuxNs111.eq (X (.inr true)) 0))).congr fun _ _ _ _ x => ?_)
    simp only [eval₂_mul, eval₂_X, eval₂_one, eval₂_zero]
    refine ⟨?_, fun h => ?_⟩
    · rintro (h | ⟨h, k⟩)
      · exact eq_inv_of_mul_eq_one_left h
      · rw [h, k, inv_zero]
    · by_cases k : x (.inr true) = 0 <;> simp [h, k]

theorem aux_lem_9647 (φ : aux_sym_7387) : AuxNs111 (fun _ _ _ x => φ.AuxNs1608 ∅ ∅ x : aux_sym_9224.K.AuxNs297 ℤ ℕ) := by
  induction φ with
  | eq a b =>
    exact eval_of_option_lem (option_eval_eq_lem a) (option_eval_eq_lem b) id (Q := fun _ _ _ y z => y = z)
      ((AuxNs111.eq (X (.inr true)) (X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | base a => exact AuxNs111.const False
  | int a => exact AuxNs111.const False
  | not a ha => exact ha.aux_decl_246
  | and a b ha hb => exact ha.aux_decl_400 hb
  | ex a ha =>
    refine AuxNs111.aux_sym_6604 (P := fun Ω _ _ x y => a.AuxNs1608 ∅ ∅ fun i => Nat.casesOn (motive := fun _ => Ω) i y x)
      ((ha.aux_sym_89 fun i => Nat.casesOn (motive := fun _ => Option ℕ) i none some).congr fun _ _ _ _ x => iff_of_eq ?_)
    congr 1
    funext i
    cases i <;> rfl
  | aux_sym_9758 l a ha => exact ha.aux_sym_89 fun i => l.getD i 0

section
variable {Ω : Type} [Field Ω] {P O : Set Ω}

theorem list_iff_lem_11 (n : ℕ) (φ : aux_sym_7387) (v : ℕ → Ω) :
    (aux_sym_7387.ex^[n] φ).AuxNs1608 P O v ↔ ∃ w : List Ω, w.length = n ∧ φ.AuxNs1608 P O (aux_sym_387 w v) := by
  induction n generalizing φ with
  | zero => simp [aux_eq_lem_1380]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [eq_of_list_lem_134]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [eq_of_list_lem_134] at hx⟩

def auxDef_6491 (φ : aux_sym_7387) : aux_sym_7387 := .not (aux_sym_7387.ex^[φ.aux_sym_293 + 1] φ.not)

theorem aux_iff_lem_1492 (φ : aux_sym_7387) (v : ℕ → Ω) : (auxDef_6491 φ).AuxNs1608 P O v ↔ ∀ w, φ.AuxNs1608 P O w := by
  rw [auxDef_6491, aux_sym_7387.AuxNs1608, list_iff_lem_11]
  refine ⟨fun h w => by_contra fun k => h ⟨(List.range (φ.aux_sym_293 + 1)).map w, by simp, fun c => k ?_⟩,
    fun h ⟨_, _, k⟩ => k (h _)⟩
  refine (AuxNs3466.aux_iff_lem_1571 φ fun i hi => ?_).1 c
  simp [aux_sym_387, Nat.lt_succ_of_le hi]

def listDef_64 (l : List ℕ) : aux_sym_170 :=
  l.foldr (fun i s => .add (.mul s (.var 0)) (.var (i + 1))) (.nat 1)

theorem finset_list_mem_lem (n : ℕ) (x : Ω) (v : ℕ → Ω) : (listDef_64 (List.range n)).eval (fun i => Nat.casesOn i x v) =
    x ^ n + ∑ i ∈ Finset.range n, v i * x ^ i := by
  suffices ∀ s : aux_sym_170, ((List.range n).foldr (fun i s => aux_sym_170.add (.mul s (.var 0)) (.var (i + 1))) s).eval
      (fun i => Nat.casesOn i x v) = s.eval (fun i => Nat.casesOn i x v) * x ^ n +
        ∑ i ∈ Finset.range n, v i * x ^ i by simpa [aux_sym_170.eval, listDef_64] using this (.nat 1)
  induction n with
  | zero => simp
  | succ n ih =>
    intro s
    rw [List.range_succ, List.foldr_append, ih, Finset.sum_range_succ]
    simp only [List.foldr, aux_sym_170.eval, Nat.rec_zero]
    ring

def listDef_57 (n : ℕ) : aux_sym_7387 := .and (.and (.not (.base (.var 0))) (.not (.int (.var 0))))
  (.ex (.eq (listDef_64 (List.range (n + 1))) (.nat 0)))

open Polynomial in
theorem aux_iff_lem_782 : (∀ n v, (listDef_57 n).AuxNs1608 P O v) ↔ P = ∅ ∧ O = ∅ ∧ IsAlgClosed Ω := by
  have e (n) (v : ℕ → Ω) : (listDef_57 n).AuxNs1608 P O v ↔ (v 0 ∉ P ∧ v 0 ∉ O) ∧
      ∃ x, x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), v i * x ^ i = 0 :=
    and_congr_right' (exists_congr fun x => by rw [← finset_list_mem_lem, ← Nat.cast_zero (R := Ω)]; rfl)
  simp only [e]
  refine ⟨fun h => ⟨Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.1,
    Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.2,
    .of_exists_root _ fun p m i => ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero i.natDegree_pos.ne'
    obtain ⟨x, hx⟩ := (h n p.coeff).2
    refine ⟨x, ?_⟩
    rw [m.as_sum, hn]
    simpa [Polynomial.eval_finsetSum] using hx
  · rintro ⟨rfl, rfl, _⟩ n v
    refine ⟨⟨id, id⟩, ?_⟩
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), Polynomial.C (v i) * Polynomial.X ^ i) (by
        rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
        · exact_mod_cast n.succ_ne_zero
        · rw [degree_X_pow]
          refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi =>
            (degree_C_mul_X_pow_le _ _).trans_lt ?_)
          exact_mod_cast Finset.mem_range.1 hi)
    exact ⟨x, by simpa [Polynomial.eval_finsetSum] using hx⟩

end

variable {A : Type} [Primcodable A]

theorem of_computable_lem {φ : A → aux_sym_7387} (h : Computable fun a => (φ a).aux_sym_293) :
    REPred fun a => ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (v : ℕ → Ω), (φ a).AuxNs1608 ∅ ∅ v := by
  have h1 : Computable fun x : ℕ × ℕ => (listDef_64 (List.range (x.2 + 1))).aux_sym_293 :=
    (aux_sym_7783.foldr (f := fun x : ℕ × ℕ => List.range (x.2 + 1)) (by fun_prop)
      (h := fun _ i s => Nat.pair 2 (Nat.pair (Nat.pair 3 (Nat.pair s (Nat.pair 0 0)))
        (Nat.pair 0 (i + 1)))) (s := fun _ => Nat.pair 1 1) (by fun_prop) (by fun_prop)).of_eq
      fun x => by
        rw [listDef_64]
        induction List.range (x.2 + 1) with
        | nil => rfl
        | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have h2 : Computable fun x : ℕ × ℕ => (listDef_57 x.2).aux_sym_293 :=
    aux_sym_7783.computable_lem_5 (.const 4) (aux_sym_7783.computable_lem_5 (.const _) (aux_sym_7783.computable_lem_5 (.const 5)
      (aux_sym_7783.computable_lem_5 (.const 0) (aux_sym_7783.computable_lem_5 h1 (.const _)))))
  have h3 : Computable fun a => (auxDef_6491 (φ a)).aux_sym_293 :=
    aux_sym_7783.computable_lem_5 (.const 3) ((aux_sym_7783.iterate (h := fun _ c => Nat.pair 5 c)
      (aux_sym_7783.computable_lem_5 (.const 5) Computable.snd) (aux_sym_7783.add h (.const 1)) (aux_sym_7783.computable_lem_5 (.const 3) h)).of_eq
        fun a => by
          induction (φ a).aux_sym_293 + 1 with
          | zero => rfl
          | succ n ih => simp only [Function.iterate_succ_apply', ih, aux_sym_7387.aux_sym_293])
  refine (AuxNs3469.of_computable_lem_51 (eq_of_computable_lem h2) ((Computable.const 0).pair h3)).of_eq fun a =>
    ⟨?_, fun k => ⟨_, rfl, fun Ω _ P O m => ?_⟩⟩
  · rintro ⟨ψ, e, k⟩ Ω _ _
    rw [aux_injective_lem_237 e] at k
    exact (aux_iff_lem_1492 _ _).1 (k Ω ∅ ∅ (aux_iff_lem_782.2 ⟨rfl, rfl, ‹_›⟩))
  · obtain ⟨rfl, rfl, _⟩ := aux_iff_lem_782.1 m
    exact (aux_iff_lem_1492 _ _).2 (k Ω)

theorem ring_hom_eval_eq_of_mvpoly_lem (q : PrimeSpectrum (MvPolynomial ℕ ℤ)) : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
    (x : ℕ → Ω), RingHom.ker (eval₂Hom (Int.castRingHom Ω) x) = q.asIdeal := by
  let L := AlgebraicClosure (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal))
  let l : MvPolynomial ℕ ℤ →+* L := ((algebraMap _ L).comp
    (algebraMap _ (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)))).comp (Ideal.Quotient.mk q.asIdeal)
  refine ⟨L, _, inferInstance, fun i => l (X i), ?_⟩
  rw [show eval₂Hom (Int.castRingHom L) (fun i => l (X i)) = l from
    ringHom_ext (fun a => by simp) fun i => by simp,
    RingHom.ker_comp_of_injective _ (f := (algebraMap _ L).comp _)
      ((algebraMap (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)) L).injective.comp (IsFractionRing.injective _ _)),
    Ideal.mk_ker]

end aux_sym_9224
