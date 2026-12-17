import Proofs.MvPolynomial.MvpolyRingHomAlgHom19
import Proofs.MvPolynomial.MvpolyPolyIdeal19

set_option linter.unusedSectionVars false

namespace aux_sym_9224

open aux_sym_9224.K MvPolynomial

variable [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] {R : Type} [CommRing R] [Algebra R aux_sym_4014] [aux_sym_8072 R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

theorem aux_lem_20660 (φ : aux_sym_7387) : AuxNs111 (fun _ _ e v => φ.AuxNs1608 ∅ ∅ (aux_decl_410 e v) : aux_sym_9224.K.AuxNs297 R ℕ) :=
  ((aux_lem_9647 φ).subst (Int.castRingHom R)
    fun i => if i % 2 = 0 then X (i / 2) else C (aux_sym_7769 (i / 2))).congr fun _ _ _ e x => iff_of_eq (by
      congr 1
      funext i
      rw [aux_decl_410]
      split_ifs <;> simp)

abbrev auxDef_10447 : Type := ℕ × ℕ × ℕ × ℕ × ℕ

def auxDef_13214 {S : Type} [CommRing S] (t : auxDef_10447) (w : ℕ → S) : Prop :=
  w t.1 * w t.2.1 + w t.2.2.1 = w t.2.2.2.1 + t.2.2.2.2

def auxDef_12254 (t : auxDef_10447) : aux_sym_7387 := .eq (.add (.mul (.var (2 * t.1 + 1)) (.var (2 * t.2.1 + 1)))
  (.var (2 * t.2.2.1 + 1))) (.add (.var (2 * t.2.2.2.1 + 1)) (.nat t.2.2.2.2))

def listDef_67 (L : List auxDef_10447) (φ : aux_sym_7387) : aux_sym_7387 := L.foldr (fun t s => .not (.and (auxDef_12254 t) s.not)) φ

theorem iff_of_list_lem_5 {K : Type} [Field K] (L : List auxDef_10447) (φ : aux_sym_7387) (v : ℕ → K) : (listDef_67 L φ).AuxNs1608 ∅ ∅ v ↔
    ((∀ t ∈ L, auxDef_13214 t fun i => v (2 * i + 1)) → φ.AuxNs1608 ∅ ∅ v) := by
  induction L with
  | nil => simp [listDef_67]
  | cons t L ih =>
    rw [List.forall_mem_cons, and_imp, ← ih]
    exact not_and_not_right

theorem ring_hom_eq_lem_22 {K : Type} [Field K] {w : ℕ → K} (h : ∀ t, auxDef_13214 t (aux_sym_7769 (R := R)) → auxDef_13214 t w) :
    ∃ e : R →+* K, ∀ i, e (aux_sym_7769 i) = w i := by
  choose g hg using aux_sym_8072.surj (R := R)
  have z : w (g 0) = 0 := by simpa [auxDef_13214] using h (g 0, g 0, g 0, g 0, 0) (by simp [auxDef_13214, hg])
  have o : w (g 1) = 1 := by simpa [auxDef_13214, z] using h (g 0, g 0, g 1, g 0, 1) (by simp [auxDef_13214, hg])
  exact ⟨{ toFun a := w (g a)
           map_one' := o
           map_zero' := z
           map_mul' a b := by
             simpa [auxDef_13214, z, eq_comm] using h (g a, g b, g 0, g (a * b), 0) (by simp [auxDef_13214, hg])
           map_add' a b := by
             simpa [auxDef_13214, o, eq_comm] using h (g 1, g a, g b, g (a + b), 0) (by simp [auxDef_13214, hg]) },
    fun i => by simpa [auxDef_13214, z] using h (g 0, g 0, g (aux_sym_7769 i), i, 0) (by simp [auxDef_13214, hg])⟩

theorem list_mem_lem_10 {φ : aux_sym_7387} (h : ∀ (c : aux_sym_2554 R) v, φ.AuxNs1608 ∅ ∅ (aux_decl_410 c.e v)) : ∃ L : List auxDef_10447,
    (∀ t ∈ L, auxDef_13214 t (aux_sym_7769 (R := R))) ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (v : ℕ → K),
      (listDef_67 L φ).AuxNs1608 ∅ ∅ v := by
  obtain ⟨C, h1, h2⟩ := (aux_lem_9647 φ).aux_decl_246
  let p (t : auxDef_10447) : MvPolynomial ℕ ℤ := X (2 * t.1 + 1) * X (2 * t.2.1 + 1) + X (2 * t.2.2.1 + 1) -
    (X (2 * t.2.2.2.1 + 1) + (t.2.2.2.2 : MvPolynomial ℕ ℤ))
  have hp {K : Type} [Field K] (v : ℕ → K) (t) : p t ∈ RingHom.ker (eval₂Hom (Int.castRingHom K) v) ↔
      auxDef_13214 t fun i => v (2 * i + 1) := by simp [p, auxDef_13214, sub_eq_zero]
  obtain ⟨S, hS⟩ := finset_i_union_mem_lem h1 (α := {t // auxDef_13214 t (aux_sym_7769 (R := R))})
    (U := fun t => PrimeSpectrum.basicOpen (p t.1))
    (fun _ => PrimeSpectrum.isConstructible_basicOpen) fun q hq => by
      obtain ⟨K, _, _, x, e⟩ := ring_hom_eval_eq_of_mvpoly_lem q
      by_contra n
      obtain ⟨f, hf⟩ := ring_hom_eq_lem_22 (R := R) (w := fun i => x (2 * i + 1)) fun t ht =>
        (hp x t).1 (by_contra fun m => n (Set.mem_iUnion.2 ⟨⟨t, ht⟩, fun u => m (e.ge u)⟩))
      refine (h2 K (Int.castRingHom K) x).2 (by rwa [show q = ⟨_, _⟩ from PrimeSpectrum.ext e.symm] at hq) ?_
      convert h ⟨K, f⟩ fun i => x (2 * i) using 1
      funext i
      rw [aux_decl_410, hf]
      split_ifs <;> congr 1 <;> omega
  refine ⟨S.toList.map Subtype.val, fun t ht => ?_, fun K _ _ v => (iff_of_list_lem_5 _ _ _).2 fun k =>
    by_contra fun n => ?_⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
    exact s.2
  · obtain ⟨t, m, u⟩ := Set.mem_iUnion₂.1 (hS ((h2 K (Int.castRingHom K) v).1 n))
    exact u ((hp v _).2 (k _ (List.mem_map_of_mem (Finset.mem_toList.2 m))))

theorem aux_sym_2504.valid {P : A → ∀ c : aux_sym_2554 R, (ℕ → c.Ω) → Prop} (h : aux_sym_2504 aux_sym_2554.e P) :
    REPred fun a => ∀ c v, P a c v := by
  obtain ⟨φ, hφ, h⟩ := h
  have d := aux_sym_8072.comp (R := R)
  have h1 : ComputablePred fun t : auxDef_10447 => auxDef_13214 t fun i => algebraMap R aux_sym_4014 (aux_sym_7769 i) :=
    aux_sym_7783.aux_eq_lem_7371 (aux_sym_7783.aux_lem_29324 (aux_sym_7783.aux_sym_3692 (d.comp (by fun_prop)) (d.comp (by fun_prop))) (d.comp (by fun_prop)))
      (aux_sym_7783.aux_lem_29324 (d.comp (by fun_prop)) (aux_sym_7783.computable_lem_715 (by fun_prop)))
  have v {g : auxDef_10447 → ℕ} (hg : Computable g) : Computable fun t => (aux_sym_170.var (2 * g t + 1)).aux_sym_293 :=
    aux_sym_7783.computable_lem_5 (.const 0) (aux_sym_7783.add (aux_sym_7783.mul (.const 2) hg) (.const 1))
  have h2 : Computable fun t : auxDef_10447 => (auxDef_12254 t).aux_sym_293 :=
    aux_sym_7783.computable_lem_5 (.const 0) (aux_sym_7783.computable_lem_5 (aux_sym_7783.computable_lem_5 (.const 2) (aux_sym_7783.computable_lem_5 (aux_sym_7783.computable_lem_5 (.const 3)
      (aux_sym_7783.computable_lem_5 (v .fst) (v (aux_sym_7783.aux_decl_90 .snd)))) (v (aux_sym_7783.aux_decl_90 (aux_sym_7783.snd .snd)))))
      (aux_sym_7783.computable_lem_5 (.const 2) (aux_sym_7783.computable_lem_5 (v (aux_sym_7783.aux_decl_90 (aux_sym_7783.snd (aux_sym_7783.snd .snd))))
        (aux_sym_7783.computable_lem_5 (.const 1) (aux_sym_7783.snd (aux_sym_7783.snd (aux_sym_7783.snd .snd)))))))
  have h3 : Computable fun x : A × List auxDef_10447 => (listDef_67 x.2 (φ x.1)).aux_sym_293 :=
    (aux_sym_7783.foldr Computable.snd (h := fun _ t s => Nat.pair 3 (Nat.pair 4
      (Nat.pair (auxDef_12254 t).aux_sym_293 (Nat.pair 3 s)))) (s := fun x => (φ x.1).aux_sym_293)
      (aux_sym_7783.computable_lem_5 (.const 3) (aux_sym_7783.computable_lem_5 (.const 4) (aux_sym_7783.computable_lem_5 (h2.comp (aux_sym_7783.aux_decl_90 Computable.snd))
        (aux_sym_7783.computable_lem_5 (.const 3) (aux_sym_7783.snd Computable.snd))))) (hφ.comp Computable.fst)).of_eq fun x => by
      rw [listDef_67]
      induction x.2 with
      | nil => rfl
      | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have e (t : auxDef_10447) : (auxDef_13214 t fun i => algebraMap R aux_sym_4014 (aux_sym_7769 i)) ↔ auxDef_13214 t (aux_sym_7769 (R := R)) := by
    rw [auxDef_13214, auxDef_13214, ← (aux_sym_8072.inj (R := R)).eq_iff]
    simp
  refine (AuxNs3469.aux_exists_lem_63 (AuxNs3469.aux_lem_24742 (aux_sym_7783.mem_of_computable_list_lem (r := fun _ t => auxDef_13214 t fun i => algebraMap R aux_sym_4014 (aux_sym_7769 i))
    (aux_sym_7783.aux_lem_18339 h1 Computable.snd) Computable.snd).to_re
    (of_computable_lem h3))).of_eq fun a => ⟨?_, fun k => ?_⟩
  · rintro ⟨L, aux_sym_5336, aux_sym_5555⟩ c v
    refine (h a c v).2 ((iff_of_list_lem_5 _ _ _).1 (aux_sym_5555 c.Ω _) fun t ht => ?_)
    have o (i : ℕ) : aux_decl_410 c.e v (2 * i + 1) = c.e (aux_sym_7769 i) := by
      rw [aux_decl_410, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
    simpa [auxDef_13214, o] using congrArg c.e ((e t).1 (aux_sym_5336 t ht))
  · obtain ⟨L, aux_sym_5336, aux_sym_5555⟩ := list_mem_lem_10 fun c v => (h a c v).1 (k c v)
    exact ⟨L, fun t ht => (e t).2 (aux_sym_5336 t ht), aux_sym_5555⟩

omit [Primcodable aux_sym_4014] [aux_sym_7783.ComputableClass] in
theorem list_option_eq_lem (ι : Type) [Finite ι] : ∃ (n : ι → ℕ) (l : List (Option ι)),
    ∀ k, l.getD (n k) none = some k := by
  obtain ⟨r, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨fun k => σ k, List.ofFn fun j => some (σ.symm j), fun k => by simp⟩

theorem aux_sym_9950.valid [Finite ι] {P : A → ∀ c : aux_sym_2554 R, (ι → c.Ω) → Prop} (h : aux_sym_9950 aux_sym_2554.e P) :
    REPred fun a => ∀ c x, P a c x := by
  obtain ⟨n, l, hn⟩ := list_option_eq_lem ι
  refine (h n).valid.of_eq fun a => ⟨fun k c x => ?_, fun k c v => k c _⟩
  simpa only [hn, Option.elim] using k c fun i => (l.getD i none).elim 0 x

theorem aux_sym_9950.lift [Finite ι] [∀ i, IsAlgClosed (Ω i)] {P : A → ∀ i, (ι → Ω i) → Prop} (h : aux_sym_9950 e P) :
    ∃ Q : A → aux_sym_9224.K.AuxNs297 R ι, aux_sym_9950 aux_sym_2554.e (fun a c x => Q a c.Ω c.e x) ∧ (∀ a, AuxNs111 (Q a)) ∧
      ∀ a i x, P a i x ↔ Q a (Ω i) (e i) x := by
  obtain ⟨n, l, hn⟩ := list_option_eq_lem ι
  obtain ⟨φ, hφ, h⟩ := h n
  refine ⟨fun a _ _ e x => (φ a).AuxNs1608 ∅ ∅ (aux_decl_410 e fun i => (l.getD i none).elim 0 x), ?_,
    fun a => ?_, fun a i x => ?_⟩
  · have b : aux_sym_2504 aux_sym_2554.e fun a (c : aux_sym_2554 R) v => (φ a).AuxNs1608 ∅ ∅ (aux_decl_410 c.e v) := ⟨φ, hφ, fun _ _ _ => .rfl⟩
    have k : aux_sym_9950 aux_sym_2554.e fun a (c : aux_sym_2554 R) (x : Option ι → c.Ω) =>
        (φ a).AuxNs1608 ∅ ∅ (aux_decl_410 c.e fun i => x (l.getD i none)) := fun m =>
      (b.aux_sym_9758 (g := fun y => (l.map m).getD y.2 (m none))
        (aux_sym_7783.computable_lem_2 (.const _) Computable.snd (.const _))).congr fun _ _ _ => by
          simp only [List.getD_map]
    exact k.subst (t := fun o _ _ x => o.elim 0 x) fun o => by
      cases o
      exacts [aux_sym_2464.aux_sym_256, aux_sym_2464.aux_sym_353 _]
  · refine ((aux_lem_20660 (φ a)).subst (RingHom.id R) fun i => (l.getD i none).elim 0 X).congr
      fun _ _ _ e x => iff_of_eq ?_
    congr 2
    funext i
    cases l.getD i none <;> simp
  · simpa only [hn, Option.elim] using h a i fun i => (l.getD i none).elim 0 x

theorem aux_sym_9950.def [Finite ι] {P : A → aux_sym_9224.K.AuxNs297 R ι} (h : aux_sym_9950 aux_sym_2554.e fun a c x => P a c.Ω c.e x) (a : A) :
    AuxNs111 (P a) := by
  obtain ⟨Q, -, h2, h3⟩ := h.lift
  exact (h2 a).congr fun K _ _ e x => (h3 a ⟨K, e⟩ x).symm

variable {K K' : Type} [Field K] [IsAlgClosed K] [Field K'] [IsAlgClosed K'] {ε : aux_sym_4014 →+* K}

theorem aux_sym_9950.decide [Finite ι] {P : A → (ι → K) → Prop}
    (h : aux_sym_9950 (Ω := fun _ => K) (aux_sym_6738 ε) fun a _ x => P a x) : ComputablePred fun a => ∀ x, P a x := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  have t (a) (c : aux_sym_2554 aux_sym_4014) : (∀ x, P a x) ↔ ∀ x, Q a c.Ω c.e x :=
    (forall_congr' (h3 a ⟨⟩)).trans (AuxNs111.transfer (P := fun Ω _ e => ∀ x, Q a Ω e x)
      (AuxNs111.all (P := fun Ω _ e _ x => Q a Ω e x) ((h2 a).aux_sym_89 Sum.inr)) fun _ => by simp)
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨h1.valid.of_eq fun a =>
    ⟨fun k => (t a ⟨K, ε⟩).2 (k _), fun k c => (t a c).1 k⟩,
    (aux_sym_9950.all (ι := Empty) (P := fun a c _ x => Q a c.Ω c.e x)
      (h1.aux_sym_89 Sum.inr)).aux_decl_246.valid.of_eq fun a =>
    ⟨fun k m => k ⟨K, ε⟩ Empty.elim ((t a _).1 m), fun k c _ m => k ((t a c).2 m)⟩⟩

theorem aux_sym_9950.aux_lem_592 {P : A → Prop}
    (h : aux_sym_9950 (Ω := fun _ => K) (aux_sym_6738 ε) fun a _ (_ : Empty → K) => P a) : ComputablePred P :=
  (aux_sym_9950.decide (P := fun a _ => P a) h).of_eq fun _ => ⟨fun k => k Empty.elim, fun k _ => k⟩

theorem aux_sym_9950.aux_decl_44 [Finite ι] (f : K →+* K') {P : A → (ι → K') → Prop}
    (h : aux_sym_9950 (Ω := fun _ => K') (aux_sym_6738 (f.comp ε)) fun a _ x => P a x) :
    aux_sym_9950 (Ω := fun _ => K) (aux_sym_6738 ε) fun a _ x => P a fun k => f (x k) := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  exact (h1.pull fun _ : PUnit.{2} => ⟨K, ε⟩).congr fun a i x =>
    ((h2 a).map f ε x).symm.trans (h3 a i _).symm

theorem aux_sym_9950.aux_sym_10485 {P : ∀ (L : Type) [Field L], (aux_sym_924 →+* L) → Prop}
    (h : aux_sym_9950 aux_sym_2554.e fun (_ : Unit) c (_ : Empty → c.Ω) => P c.Ω c.e)
    (k : P K (ε.comp (algebraMap aux_sym_924 aux_sym_4014))) : AuxNs3287 id fun M : ℕ => M ≠ 0 ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (e : aux_sym_924 →+* L), (M : L) ≠ 0 → P L e := by
  have : CharZero K := charZero_of_injective_ringHom ε.injective
  refine AuxNs3287.aux_sym_152 ((AuxNs3469.aux_lem_24742 (aux_sym_7783.aux_eq_lem_7371 Computable.id (.const 0)).not.to_re
    (((aux_sym_2464.aux_sym_121 Computable.id).eq aux_sym_2464.aux_sym_256).aux_decl_246.aux_lem_508 (h.comp (.const ()))).valid).of_eq fun M =>
      and_congr_right' ⟨fun m L _ _ e => m ⟨L, e⟩ Empty.elim, fun m c _ => m c.Ω c.e⟩) ?_
  have : @Algebra.IsAlgebraic ℤ aux_sym_924 _ _ (Ring.toIntAlgebra _) :=
    ⟨fun x => (integralClosure.isIntegral x).isAlgebraic⟩
  exact AuxNs111.aux_sym_10485 (aux_sym_9950.def (P := fun _ L _ e _ => P L e) h ())
    (ε.injective.comp Subtype.val_injective) k

theorem AuxNs399.aux_sym_35 [Finite ι] {Z : (ι → K) → Prop} (h : AuxNs399 ε Z) : AuxNs3287 id fun X : List aux_sym_4014 =>
    ∀ σ : RingAut K, (∀ x ∈ X, σ (ε x) = ε x) → ∀ y, Z y → Z fun k => σ (y k) := by
  obtain ⟨n, l, hn⟩ := list_option_eq_lem ι
  obtain ⟨φ, -, h⟩ := h n
  refine AuxNs3287.val ((List.range ((φ ()).aux_sym_293 + 1)).map aux_sym_7769) fun σ k y m => ?_
  have a := h () ⟨⟩ fun i => (l.getD i none).elim 0 y
  have b := h () ⟨⟩ fun i => σ ((l.getD i none).elim 0 y)
  simp only [hn, Option.elim_some] at a b
  refine b.2 ((AuxNs3466.aux_iff_lem_1571 _ fun i hi => ?_).1
    (((aux_lem_9647 (φ ())).map (σ : K →+* K) (Int.castRingHom K) _).2 (a.1 m)))
  simp only [aux_decl_410]
  split_ifs
  · rfl
  · exact k _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))

end aux_sym_9224
