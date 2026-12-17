module
public import Proofs.Derivation.DerivationMvpolyAlgHom9
public import Proofs.MvPolynomial.MvpolyAlgHomOption
public import Proofs.MvPolynomial.MvpolyAevalSum
public import Proofs.MvPolynomial.MvpolyAevalNeZero3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace AuxNs3328
variable {T : AuxNs3260 ρ} {t : ℕ} {E : AuxNs3328 T t}

theorem AuxNs260.aux_lem_8207 (hF : AuxNs5208) (hρ : AuxNs70 ρ) (hT : ∀ j, T.AuxStruct170 j) (D : E.AuxNs260) :
    E.mvpolyAlgHomDef_32 := by
  classical
  obtain ⟨n, ρ', h_step_39170, hV, hC⟩ := D.aux_lem_26256 hρ hT
  let G := D.group hT hV hC
  obtain ⟨o, e, h0⟩ := G.cover (0 : E.aux_sym_3628 k)
  obtain ⟨-, M, cF, hhom, h_step_3470, h_step_13865⟩ := hF k (cardDef_61 r t) (Fin n) ρ' G o e h0
  have hinv : ∀ a l, ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      D.mvpolyAlgHomAevalDef_27 cF a l P κ := fun a l => D.aux_lem_31044 hT hV hC h0 h_step_13865 a l
  choose P κ h_step_30040 using hinv
  choose D₀ h_step_19176 using fun (a c : Fin (cardDef_61 r t + 1)) (m : Fin (r + 1)) =>
    mvpoly_aeval_ne_zero_lem_49 (k := k) c (fun m => aux_sym_271 r t (index r t c).1 m (index r t c).2.2)
      (P a (index r t c).2.1 m)
  let d := Finset.univ.sup fun p : Fin (cardDef_61 r t + 1) × Fin (cardDef_61 r t + 1) × Fin (r + 1) =>
    D₀ p.1 p.2.1 p.2.2
  have hd : ∀ a c m, D₀ a c m ≤ d := fun a c m =>
    Finset.le_sup (f := fun p : Fin (cardDef_61 r t + 1) × Fin (cardDef_61 r t + 1) × Fin (r + 1) =>
      D₀ p.1 p.2.1 p.2.2) (Finset.mem_univ (a, c, m))
  choose aux_sym_4628 h_step_34179 h_step_49496 using fun a c m => h_step_19176 a c m d (hd a c m)
  let h_step_52041 : Fin (cardDef_61 r t + 1) → Fin (cardDef_61 r t + 1) → Fin (cardDef_61 r t + 1) →
      MvPolynomial (Fin (cardDef_61 r t + 1)) k := fun a c l =>
    if auxDef_2129 r t c then cF a c l * MvPolynomial.X c ^ (d + 1)
    else mvpolySumDef_12 c d (aux_sym_4628 a c) (κ a (index r t c).2.1) l * MvPolynomial.X c ^ M
  have h_step_40667 : ∀ c : Fin (cardDef_61 r t + 1), aux_sym_271 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2 = c :=
    fun c => (index r t).symm_apply_apply c
  have h_step_206 : ∀ l : Fin (r + 1), auxDef_2129 r t (aux_sym_271 r t l l none) := fun l => by
    simp [auxDef_2129]
  have hint : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (cardDef_61 r t + 1) → L},
      InteriorInternal (finsetDef_50 r t) x → ∃ b₀, x (aux_sym_271 r t b₀ b₀ none) ≠ 0 := by
    rintro L _ _ x ⟨c, hc, hx⟩
    obtain ⟨b₀, rfl⟩ := (aux_iff_lem_1951 c).1 ((aux_iff_lem_764 c).1 hc)
    exact ⟨b₀, hx⟩
  have aux_sym_8036 : ∀ {L : Type} [Field L] [Algebra k L] {x : Fin (cardDef_61 r t + 1) → L}, (∀ i, aeval x (ρ' i) = 0) →
      InteriorInternal (finsetDef_50 r t) x → ∀ {c}, x c ≠ 0 → ∀ ε, x (aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 ε) ≠ 0 := by
    intro L _ _ x hx hI c hc ε
    obtain ⟨b₀, hb₀⟩ := hint hI
    exact D.ne_zero_of_option_aeval_lem hT h_step_39170 hC hx hb₀ hc ε
  have hvc : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (cardDef_61 r t + 1))
      (x y : Fin (cardDef_61 r t + 1) → L), auxDef_2129 r t c → x c ≠ 0 →
      auxDef_5937 (M + (d + 1)) (h_step_52041 a c) (finsetDef_50 r t c) c x y = auxDef_5937 M (cF a c) ∅ c x y := by
    intro L _ _ a c x y hc hxc
    rw [(aux_iff_lem_764 c).2 hc, ← eq_of_mvpoly_lem_138 (cF a c) (d + 1) hxc]
    congr 1
    funext l
    simp only [h_step_52041, if_pos hc]
  have h_step_756 : ∀ {L : Type} [Field L] [Algebra k L] (a c : Fin (cardDef_61 r t + 1))
      (x y : Fin (cardDef_61 r t + 1) → L), ¬ auxDef_2129 r t c → x c ≠ 0 →
      auxDef_5937 (M + (d + 1)) (h_step_52041 a c) (finsetDef_50 r t c) c x y =
        auxDef_5937 (d + 1) (mvpolySumDef_12 c d (aux_sym_4628 a c) (κ a (index r t c).2.1)) (finsetDef_50 r t c) c x y := by
    intro L _ _ a c x y hc hxc
    rw [← eq_of_mvpoly_lem_138 (mvpolySumDef_12 c d (aux_sym_4628 a c) (κ a (index r t c).2.1)) M hxc, add_comm M]
    congr 1
    funext l
    simp only [h_step_52041, if_neg hc]
  have aux_sym_1515 : ∀ {L : Type} [Field L] [Algebra k L] {x y : Fin (cardDef_61 r t + 1) → L},
      aux_sym_5167.AuxNs3151.AuxNs332 ρ' x y → InteriorInternal (finsetDef_50 r t) x → ∀ a c, x c ≠ 0 →
      auxDef_5937 (M + (d + 1)) (h_step_52041 a c) (finsetDef_50 r t c) c x y =
        auxDef_5937 M (cF a (aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 none)) ∅
          (aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 none) x y := by
    intro L _ _ x y hxy hI a c hxc
    by_cases hc : auxDef_2129 r t c
    · have hcc : aux_sym_271 r t (index r t c).2.1 (index r t c).2.1 none = c := by
        obtain ⟨h1, h2⟩ := hc
        conv_rhs => rw [← h_step_40667 c]
        rw [h1, h2]
      rw [hcc, hvc a c x y hc hxc]
    · have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
      have hc' : x (aux_sym_271 r t (index r t c).1 (index r t c).2.1 (index r t c).2.2) ≠ 0 := by rwa [h_step_40667 c]
      rw [h_step_756 a c x y hc hxc, alg_hom_aeval_of_mvpoly_lem_7 hc d (aux_sym_4628 a c) _ y hxc (aux_sym_8036 hx hI hxc none)
          (fun j => aux_sym_8036 hx hI hxc _),
        alg_hom_aeval_of_mvpoly_lem_9 D hT h_step_39170 hC hhom h_step_3470 (h_step_30040 a (index r t c).2.1) hxy (aux_sym_8036 hx hI hxc none) hc', h_step_40667 c]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [h_step_49496 a c m L x hxc]
      beta_reduce
      field_simp
      ring
  refine ⟨cardDef_61 r t, n, ρ', G, fun R _ _ => AddEquiv.refl _, o, e,
    ⟨M + (d + 1), cardDef_61 r t + 1, h_step_52041, finsetDef_50 r t, ?_, ?_, ?_, ?_⟩, rfl, h_step_39170, fun R S _ _ _ _ f P => rfl, h0,
    fun b => aux_iff_lem_764 b, ?_⟩
  · intro a c l
    by_cases hc : auxDef_2129 r t c
    · simp only [h_step_52041, if_pos hc]
      exact (hhom a c l).mul (isHomogeneous_X_pow c (d + 1))
    · simp only [h_step_52041, if_neg hc]
      rw [add_comm M]
      exact (of_mvpoly_lem_115 c d (h_step_34179 a c) _ l).mul (isHomogeneous_X_pow c M)
  · intro L _ _ x hx hI c hxc l hl
    rcases aux_sym_10962 hl with rfl | ⟨j, rfl⟩
    · exact aux_sym_8036 hx hI hxc none
    · exact aux_sym_8036 hx hI hxc _
  · intro L _ _ x hx hI a c hxc
    by_cases hc : auxDef_2129 r t c
    · rw [hvc a c x x hc hxc]
      have h1 : ∑ l, aeval x (cF a c l) * x l = 0 := by simpa using congrArg (aeval x) (h_step_3470 a c)
      simp [auxDef_5937, h1]
    · rw [h_step_756 a c x x hc hxc, alg_hom_aeval_of_mvpoly_lem_7 hc d (aux_sym_4628 a c) _ x hxc (aux_sym_8036 hx hI hxc none)
        (fun j => aux_sym_8036 hx hI hxc _)]
      rw [Finset.sum_eq_zero (fun m _ => by rw [show ∀ u v : L, u * v - v * u = 0 from fun u v => by ring,
          zero_div, mul_zero]),
        Finset.sum_eq_zero (fun j _ => by rw [div_self (aux_sym_8036 hx hI hxc _), div_self (aux_sym_8036 hx hI hxc none), sub_self,
          mul_zero]), add_zero]
  · intro L _ _ x y hxy hI a b b' hb hb'
    have hx : ∀ i, aeval x (ρ' i) = 0 := fun i => (hxy.2 i).1
    rw [aux_sym_1515 hxy hI a b hb, aux_sym_1515 hxy hI a b' hb',
      ← AuxNs2311.aeval_sum_eq_of_mvpoly_lem_4 (hhom a _) (h_step_3470 a _) (aux_sym_8036 hx hI hb none),
      ← AuxNs2311.aeval_sum_eq_of_mvpoly_lem_4 (hhom a _) (h_step_3470 a _) (aux_sym_8036 hx hI hb' none)]
    exact AuxNs3260.aeval_sum_lem_8 G h_step_39170 h_step_13865 hxy (aux_sym_8036 hx hI hb none) (aux_sym_8036 hx hI hb' none) (h_step_206 _) (h_step_206 _) a
  · intro R _ _ b x y P Q hP hQ
    show G.aux_sym_6738 (P - Q) o fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
      TrivSqZeroExt.inr (∑ l, aeval x (h_step_52041 a b l) * y l)
    by_cases hb : auxDef_2129 r t b
    · have hxb : x b = 1 := by simpa using congrArg TrivSqZeroExt.fst (G.aux_sym_4737 hQ).1
      have h_step_55675 : (fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) +
          TrivSqZeroExt.inr (∑ l, aeval x (h_step_52041 a b l) * y l) : Fin (cardDef_61 r t + 1) → DualNumber R) =
          fun a => TrivSqZeroExt.inl (algebraMap k R (e a)) + TrivSqZeroExt.inr (∑ l, aeval x (cF a b l) * y l) :=
        funext fun a => by simp only [h_step_52041, if_pos hb, map_mul, map_pow, aeval_X, hxb, one_pow, mul_one]
      rw [h_step_55675]
      exact h_step_13865 R b x y P Q hP hQ
    · by_cases hR : Subsingleton R
      · have : Subsingleton (DualNumber R) :=
          ⟨fun u v => TrivSqZeroExt.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
        have h := h_step_13865 R b x y P Q hP hQ
        convert h using 1
      · rw [not_subsingleton_iff_nontrivial] at hR
        have : Nontrivial (DualNumber R) :=
          ⟨⟨0, 1, fun h => zero_ne_one (α := R) (by simpa using congrArg TrivSqZeroExt.fst h)⟩⟩
        exact absurd (G.aux_sym_4741 hQ) hb

end AuxNs3328
end AuxNs3019.AuxNs3294
