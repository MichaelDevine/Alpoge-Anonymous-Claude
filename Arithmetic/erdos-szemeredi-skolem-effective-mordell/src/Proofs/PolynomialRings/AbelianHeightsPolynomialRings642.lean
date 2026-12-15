module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsNs810

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

namespace PolynomialRingsNs908

open MvPolynomial

def polynomialRingsDef_642 {β : Type} (L : List β) (k : ℕ) : List (List β) :=
  Nat.rec (motive := fun _ => List (List β)) [[]]
    (fun _ acc => L.flatMap fun a => acc.map (List.cons a)) k

theorem polynomial_rings_prop_of_abs_lem_10 {β : Type} (L : List β) :
    ∀ l : List β, (∀ x ∈ l, x ∈ L) → l ∈ polynomialRingsDef_642 L l.length
  | [], _ => by simp [polynomialRingsDef_642]
  | a :: l, h => by
    change a :: l ∈ L.flatMap fun b => (polynomialRingsDef_642 L l.length).map (List.cons b)
    exact List.mem_flatMap.2 ⟨a, h a (by simp), List.mem_map.2
      ⟨l, polynomial_rings_prop_of_abs_lem_10 L l (fun x hx => h x (by simp [hx])), rfl⟩⟩

theorem polynomial_rings_prop_lem_1398 {β : Type} [Primcodable β] :
    Primrec₂ (polynomialRingsDef_642 : List β → ℕ → List (List β)) :=
  Primrec.nat_rec' (f := fun p : List β × ℕ => p.2) (g := fun _ => ([[]] : List (List β)))
    (h := fun p q => p.1.flatMap fun a => q.2.map (List.cons a)) Primrec.snd (Primrec.const _)
    (Primrec.list_flatMap (Primrec.fst.comp Primrec.fst)
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)

def polynomialRingsDef_846 (s : ℕ) : List ℤ := (List.range (2 * s + 1)).map (Denumerable.ofNat ℤ)

theorem abs_le_lem_1968 : Primrec polynomialRingsDef_846 :=
  Primrec.list_map (Primrec.list_range.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)))
    ((Primrec.ofNat ℤ).comp Primrec.snd).to₂

theorem polynomial_rings_lt_of_abs_lem {s : ℕ} {a : ℤ} (h : |a| ≤ s) : Encodable.encode a < 2 * s + 1 := by
  have he : ∀ b : ℤ, Encodable.encode b = Equiv.natSumNatEquivNat (Equiv.intEquivNatSumNat b) :=
    fun _ => rfl
  rw [he]
  rcases a with n | n
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inl]
    have : (n : ℤ) ≤ s := by simpa using h
    omega
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inr]
    have h2 : |Int.negSucc n| = (n : ℤ) + 1 := by
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]
    have : (n : ℤ) + 1 ≤ s := h2 ▸ h
    omega

theorem polynomial_rings_mem_of_abs_lem_4 {s : ℕ} {a : ℤ} (h : |a| ≤ s) : a ∈ polynomialRingsDef_846 s :=
  List.mem_map.2
    ⟨Encodable.encode a, List.mem_range.2 (polynomial_rings_lt_of_abs_lem h), Denumerable.ofNat_encode a⟩

def polynomialRingsDef_358 (n s : ℕ) : List (List ℕ) := polynomialRingsDef_642 (List.range (s + 1)) n

def polynomialRingsDef_68 (n s : ℕ) : List (List ℕ × ℤ) :=
  (polynomialRingsDef_358 n s).flatMap fun e => (polynomialRingsDef_846 s).map fun a => (e, a)

def polynomialRingsDef_52 (n s : ℕ) : List PolynomialRingsNs810 :=
  (List.range ((polynomialRingsDef_358 n s).length + 1)).flatMap (polynomialRingsDef_642 (polynomialRingsDef_68 n s))

def polynomialRingsDef_694 (s : ℕ) : List (ℕ × List PolynomialRingsNs810) :=
  (List.range (s + 1)).flatMap fun n =>
    ((List.range (s + 1)).flatMap (polynomialRingsDef_642 (polynomialRingsDef_52 n s))).map fun l => (n, l)

theorem polynomial_rings_eq_lem_5010 : Primrec₂ polynomialRingsDef_358 :=
  polynomial_rings_prop_lem_1398.comp (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) Primrec.fst

theorem polynomial_rings_eq_lem_1640 : Primrec₂ polynomialRingsDef_68 :=
  Primrec.list_flatMap polynomial_rings_eq_lem_5010
    (Primrec.list_map (abs_le_lem_1968.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

theorem polynomial_rings_eq_lem_3462 : Primrec₂ polynomialRingsDef_52 :=
  Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp polynomial_rings_eq_lem_5010)))
    (polynomial_rings_prop_lem_1398.comp (polynomial_rings_eq_lem_1640.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂

theorem mvpoly_poly_eq_lem_2036 : Primrec polynomialRingsDef_694 :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    (Primrec.list_map
      (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
        (polynomial_rings_prop_lem_1398.comp
          (polynomial_rings_eq_lem_3462.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
          Primrec.snd).to₂)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

def mvpolyPolySuppDef_12 {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : PolynomialRingsNs810 :=
  p.support.toList.map fun d : Fin n →₀ ℕ => (List.ofFn (d : Fin n → ℕ), p.coeff d)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_700 {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    (mvpolyPolySuppDef_12 p).mvpolyPolyProdDef n = p := by
  have h_abs_hyp_36 : ∀ d : Fin n →₀ ℕ, C (p.coeff d) * ∏ i : Fin n, X i ^ (List.ofFn d).getD i 0 =
      monomial d (p.coeff d) := by
    intro d
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [List.getD_eq_getElem?_getD]
  unfold PolynomialRingsNs810.mvpolyPolyProdDef mvpolyPolySuppDef_12
  rw [List.map_map]
  simp only [Function.comp_def, h_abs_hyp_36]
  rw [Finset.sum_map_toList, support_sum_monomial_coeff]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_224 {n s : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (h : ∀ d ∈ p.support, (∀ i, d i ≤ s) ∧ |p.coeff d| ≤ s) : mvpolyPolySuppDef_12 p ∈ polynomialRingsDef_52 n s := by
  classical
  have matrix_linear_eq_lem_5150 : ∀ d ∈ p.support, List.ofFn (d : Fin n → ℕ) ∈ polynomialRingsDef_358 n s := by
    intro d hd
    have := polynomial_rings_prop_of_abs_lem_10 (List.range (s + 1)) (List.ofFn (d : Fin n → ℕ)) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact List.mem_range.2 (Nat.lt_succ_of_le ((h d hd).1 i)))
    simpa [polynomialRingsDef_358] using this
  have hcard : p.support.card ≤ (polynomialRingsDef_358 n s).length := by
    calc p.support.card = (p.support.image fun d : Fin n →₀ ℕ => List.ofFn (d : Fin n → ℕ)).card :=
          (Finset.card_image_of_injective _ fun a b hab =>
            DFunLike.coe_injective (List.ofFn_injective hab)).symm
      _ ≤ (polynomialRingsDef_358 n s).toFinset.card :=
          Finset.card_le_card fun x hx => by
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
            exact List.mem_toFinset.2 (matrix_linear_eq_lem_5150 d hd)
      _ ≤ _ := List.toFinset_card_le _
  refine List.mem_flatMap.2 ⟨(mvpolyPolySuppDef_12 p).length, ?_, polynomial_rings_prop_of_abs_lem_10 _ _ ?_⟩
  · simpa [mvpolyPolySuppDef_12, Nat.lt_succ_iff] using hcard
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    have hd' := Finset.mem_toList.1 hd
    exact List.mem_flatMap.2 ⟨_, matrix_linear_eq_lem_5150 d hd', List.mem_map.2 ⟨_, polynomial_rings_mem_of_abs_lem_4 (h d hd').2, rfl⟩⟩

theorem polynomial_rings_mem_lem_602 {s n : ℕ} {l : List PolynomialRingsNs810} (hn : n ≤ s) (hl : l.length ≤ s)
    (h : ∀ c ∈ l, c ∈ polynomialRingsDef_52 n s) : (n, l) ∈ polynomialRingsDef_694 s :=
  List.mem_flatMap.2 ⟨n, List.mem_range.2 (Nat.lt_succ_of_le hn), List.mem_map.2
    ⟨l, List.mem_flatMap.2 ⟨l.length, List.mem_range.2 (Nat.lt_succ_of_le hl),
      polynomial_rings_prop_of_abs_lem_10 _ l h⟩, rfl⟩⟩

end PolynomialRingsNs908

end Arithmetic2.AbelianHeights
