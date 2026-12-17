import Proofs.WittVector.WittNumberFieldMvpoly58
import Proofs.MvPolynomial.MvpolyPrimeNnreal5
import Proofs.WittVector.WittMvpolySubmoduleEq59
import Proofs.WittVector.WittNumberFieldMvpolyLe14
import Proofs.WittVector.WittMvpolySubmodule117

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058
  aux_sym_5167.aux_sym_10058.AuxStruct12 aux_sym_349
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

variable [AuxNs32]

def AuxNs5316 : Prop := AuxNs4403 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : aux_sym_87 (fun _ : κ => n)) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s)) (aux_sym_2868 : ℝ),
      3 * auxDef_12410 k s * N < aux_sym_377 p 1 B → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → k * aux_sym_377 p 1 B + aux_sym_2868 < N →
      auxDef_8905 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl) (aux_decl_973 κ n i ⊓ aux_sym_5747 κ n)
        (aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n
          (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (wittMvpolyPrimeDef_24 p n ρ) (monomial B 1)) * A)

def AuxNs1013 : Prop := AuxNs4403 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s)) (aux_sym_2868 : ℝ),
      0 ≤ gg → (gg + 3 * auxDef_12410 k s) * N < E → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → k * (E : ℝ) + aux_sym_2868 < N →
      auxDef_8905 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl)
        (aux_decl_973 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + auxDef_12410 k s)))
        (aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n (aux_sym_2528 p _ _ (X (pl i))) ^ E * A)

def AuxNs4579 : Prop := AuxNs4403 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n))
        (A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s)) (aux_sym_7604 aux_sym_2868 : ℝ),
      0 < (i : ℕ) → C ∈ submoduleDef_45 p _ _ 1 aux_sym_7604 → A ∈ submoduleDef_45 p _ _ 1 aux_sym_2868 → aux_sym_7604 + aux_sym_2868 < N →
      ∃ S : Finset (aux_sym_87 (fun _ : ι => n)), (∀ J ∈ S, aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N ∧
          algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (aux_decl_923 (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              submoduleDef_45 p _ _ 1 aux_sym_7604 ∧
          ∀ i' : Fin s, i' < i → algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (aux_decl_923 (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i')) (2 * auxDef_12410 k s * N)) ∧
        auxDef_8905 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl) (aux_decl_973 κ n i)
            (aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (aux_decl_923 (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) * A)

def primeProdDef_3 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι)
      (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : AuxStruct7 ι Unit s k) (N : ℝ),
    auxDef_4726 x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    AuxNs32.sz k < p → (AuxNs32.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (aux_sym_10237 k s (i + 1) N) → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)),
      (∀ a, P a ∈ submodulePrimeIInfDef_2 p n k (wittMvpolyPrimeDef_24 p n ρ) τ γ (fun j (_ : Unit) => aux_sym_2528 p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s),
          R ∈ submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i)) (auxDef_10970 k s (i + 1) * N) →
        R ∈ submoduleDef_45 p _ _ 1 (finsetSumDef_30 k s (i + 1) * N) →
        auxDef_8905 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl) (aux_sym_1660 κ n x i)
          ((∏ a, aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def AuxNs2906 : Prop := AuxNs4403 → primeCardProdDef_2 → AuxNs4340 → AuxNs5316 → AuxNs1013 → AuxNs4579 → primeProdDef_3

def AuxNs1878 : Prop := AuxNs5972 → AuxNs4403 → mvpolyPrimeFinsetDef AuxNs32.aux_sym_7090 →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι)
    (x : AuxStruct7 ι Unit s k) (N : ℝ) (dp : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ Unit s → ℝ)
    (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    AuxNs32.sz k < p → (AuxNs32.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → AuxNs4035 x dq →
    E.sumDef_13 (listDef_82 ι κ Unit n s k x) (auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N
        (mvpolyDef_76 (s := s) (k := k) n z ρ pl)) dp (1 / (AuxNs32.sz k : ℝ)) →
    ∀ i : Fin s, auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl) (aux_sym_10233 κ n i)
        (aux_sym_1660 κ n x i) ≤ aux_sym_8628 k s i / AuxNs32.sz k

def AuxNs5318 : Prop := AuxNs5972 → AuxNs5497 → AuxNs4403 → mvpolyPrimeFinsetDef AuxNs32.aux_sym_7090 → primeProdDef_3 →
    AuxNs1878 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : AuxStruct7 ι Unit s k) (N : ℝ)
    (dp : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    AuxNs32.sz k < p → (AuxNs32.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → AuxNs4035 x dq →
    E.sumDef_13 (listDef_82 ι κ Unit n s k x) (auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N
        (mvpolyDef_76 (s := s) (k := k) n z ρ pl)) dp (1 / (AuxNs32.sz k : ℝ)) →
    auxDef_4726 x (fun j _ => g j) τ γ → mvpolyPrimeDef_17 p n s k z ρ pl g τ γ

def auxDef_4213 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : AuxStruct7 ι Unit s k),
  auxDef_2936 (listDef_82 ι κ Unit n s k x)

def AuxNs2163 : Prop := AuxNs4549 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type)
    [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k →
        AuxNs6177 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : AuxStruct7 ι Unit s k),
    (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ aux_sym_4393 (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) *
        (aux_sym_2211 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, numberFieldMvpolyCoeffDef_7 k ((Q + 1) * AuxNs32.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) →
        auxDef_4726 x (fun j _ => g j) τ γ →
    LogStruct6 (listDef_82 ι κ Unit n s k x) Q J q M (mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl)
      (auxDef_2857 (s := s) (k := k) n e pl)

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

open aux_sym_5167.aux_sym_10058.AuxStruct12.AuxNs5316 in
theorem aux_lem_24574 [AuxNs32] : AuxNs5316 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A aux_sym_2868 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (aux_sym_6157 ι κ Unit s)) l, 0 ≤ aux_sym_5845 T l := fun T l => by
    unfold aux_sym_5845; split_ifs <;> norm_num
  rw [← of_mvpoly_lem_58 (s := s) p ρ B, sum_lem_226 _ _ A
      (fun a => auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_836 κ)) a)]
  set G := ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (auxDef_12048 κ n p) (monomial B 1) with hG
  set σ := ev (aux_sym_1256.aux_sym_7932 p) (auxDef_9613 κ n) (wittMvpolyEvalDef_4 (n := n) s p ρ) with hσ
  set y := mvpolyDef_76 (s := s) (k := k) n z ρ pl with hy
  have aux_sym_8921 : ∀ a ∈ G.support, aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset (Bool × κ))) a = aux_sym_377 p 1 B :=
      fun a ha => by
    have e1 : aux_sym_377 p (1 : κ → ℝ) B = aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [aux_sym_5845]
    rw [e1, aux_lem_28964 (p := p) (dep := auxDef_9613 κ n) (n := n) (fun _ => le_rfl) _ a,
      aux_lem_28964 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B,
          finset_finsupp_lem_2 p B a ha]
  have h_step_50906 : ∀ S : Finset (aux_sym_87 (auxDef_9613 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ aux_sym_8139 p (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := finset_mem_of_mvpoly_lem (s := s) p hn hk ρ hρ a
      rw [aux_sym_8921 a (hS ha)] at h1
      have h2 := aux_sym_3570 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact aux_iff_lem_1151.2 fun b hb => (aux_sym_6919.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_836 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        submoduleComapDef (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) (y (.inl ()))
          (aux_sym_5845 (aux_sym_7994 (ι := ι) (φ := Unit) (s := s) κ)) (auxDef_12410 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, aux_eq_lem_5123]
    refine Submodule.sum_mem _ fun a ha => ?_
    have aux_sym_2090 := (Finset.mem_filter.1 ha).2
    have h1 := mem_of_mvpoly_lem_92 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ submoduleDef_80 p (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p)
        (aux_sym_5845 (aux_sym_7994 (ι := ι) (φ := Unit) (s := s) κ)) (auxDef_12410 k s * N) :=
      aux_iff_lem_549.2 fun b hb => aux_sym_2090.trans_le (aux_iff_lem_1923.1 h1 b hb)
    have h3 := aux_mem_lem_1528 h2 (aux_iff_lem_1923.2 fun b _ => aux_le_lem_931 (hω _) b : A ∈ submoduleDef_52 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_step_27836 : ∀ g : ι → Fin (aux_sym_1120 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_836 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        submoduleComapDef (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) (y (.inr (.inr (i, g))))
          (aux_sym_5845 (aux_sym_6772 (ι := ι) (φ := Unit) κ i)) (2 * auxDef_12410 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨aux_sym_4153, aux_sym_2090⟩ := Finset.mem_filter.1 ha
    have hsplit : aux_sym_377 p (aux_sym_5845 (Finset.univ : Finset (Bool × κ))) a =
        aux_sym_377 p (aux_sym_5845 (aux_sym_836 κ)) a + aux_sym_377 p (aux_sym_5845 (aux_sym_2899 κ)) a := by
      rw [← aux_eq_lem_6948]; congr 1; funext aux_sym_10091
      rcases aux_sym_10091 with ⟨b, c⟩; cases b <;> simp [aux_sym_5845, aux_sym_836, aux_sym_2899]
    have hE : 2 * auxDef_12410 k s * N < aux_sym_377 p (aux_sym_5845 (aux_sym_2899 κ)) a := by
      have := aux_sym_8921 a aux_sym_4153; push Not at aux_sym_2090; linarith
    have h1 := mem_of_mvpoly_lem_16 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ submoduleComapDef (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) (y (.inr (.inr (i, g))))
        (aux_sym_5845 (aux_sym_6772 (ι := ι) (φ := Unit) κ i)) (2 * auxDef_12410 k s * N) :=
      Submodule.mem_comap.2 (aux_iff_lem_549.2 fun b hb => hE.trans_le (aux_iff_lem_1923.1 h1 b hb))
    have h3 := aux_mem_lem_796 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold auxDef_8905
  refine ⟨add_mem (h_step_50906 _ (Finset.filter_subset _ _)) (h_step_50906 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N y (aux_decl_973 κ n i) ⊔ submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N y (aux_sym_5747 κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, h_step_50906 _ (Finset.filter_subset _ _)⟩, ?_,
      ⟨_, h_step_50906 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold aux_decl_973
  refine mem_of_prime_list_lem p _ N y _ _ (h_step_27836 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_step_27836 _

open aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845 (aux_mem_lem_966 aux_le_lem_303) in
theorem aux_lem_9002 [AuxNs32] : AuxNs4579 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A aux_sym_7604 aux_sym_2868 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have h_step_19844 : aux_sym_240 (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support,
        algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
          ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i)
              (monomial J 1) := by
    rw [← WittMvpolyNs20.aux_lem_7081 (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← WittMvpolyNs20.aux_lem_14149 (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      aux_decl_174 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [WittMvpolyNs20.aux_lem_4459]
  have aux_sym_8921 : ∀ J : aux_sym_87 (fun _ : ι => m + 1),
      algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        submoduleDef_45 p _ _ 1 aux_sym_7604 := by
    intro J
    have hB := WittMvpolyNs20.mem_of_finset_lem_38 (AuxStruct12.AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (WittMvpolyNs20.finset_lem_16 (p := p) i) (aux_mem_lem_2196 J hC)
    have hH := WittMvpolyNs20.mem_of_finset_lem_37 (AuxStruct12.AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s))
      (WittMvpolyNs20.of_finset_lem_185 (p := p) Finset.univ i) J 1
    rw [WittMvpolyNs20.aux_lem_4459, aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845.finset_eq_lem_42] at hB
    rw [aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs2845.finset_eq_lem_42] at hH
    exact aux_mem_lem_966 (fun _ => le_rfl) (by
        simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (aux_sym_3570 hB hH)
  have hoff : ∀ J : aux_sym_87 (fun _ : ι => m + 1), aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N → ∀ i' : Fin s, i' < i →
      algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        submoduleDef_45 p _ _ (aux_sym_5845 (aux_sym_6772 κ i')) (2 * auxDef_12410 k s * N) := by
    intro J aux_sym_5952 i' hi'
    have hB := WittMvpolyNs20.mem_of_finset_lem_38 (AuxStruct12.AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s)) le_rfl
      (WittMvpolyNs20.aux_lem_20654 (p := p) hi') (aux_mem_lem_2196 J hC)
    have hH := WittMvpolyNs20.mem_of_finset_lem_37 (AuxStruct12.AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s))
      (WittMvpolyNs20.of_finset_lem_185 (p := p) (aux_sym_6772 κ i') i) J 1
    rw [WittMvpolyNs20.aux_lem_4459] at hB
    exact aux_mem_lem_966 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact aux_sym_5952)
          (aux_sym_3570 hB hH)
  refine ⟨(aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
      (fun J => aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
    fun J aux_sym_5952 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 aux_sym_5952).2
    exact ⟨hJ', aux_sym_8921 J, hoff J hJ'⟩
  ·
    have hsplit : aux_sym_240 (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A =
        ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => ¬ aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A := by
      rw [h_step_19844, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support
            (fun J => aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have h_step_50906 : ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => ¬ aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        aux_sym_8139 p (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p) N :=
      Submodule.sum_mem _ fun J _ => aux_iff_lem_1151.2 fun a ha =>
          (aux_sym_6919.1 (aux_sym_3570 (aux_sym_8921 J) hA) a ha).trans_lt hN
    have aux_sym_2202 : ∀ g : ι → Fin (aux_sym_1120 ι (m + 1) s k + 1),
        ∑ J ∈ (aux_sym_1175 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) C).support.filter
            (fun J => ¬ aux_sym_377 p 1 J ≤ 2 * auxDef_12410 k s * N),
          algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) *
            ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => m + 1) (aux_decl_923 (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        submoduleComapDef (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p)
            (mvpolyDef_76 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (aux_sym_5845 (aux_sym_6772 κ i)) (2 * auxDef_12410 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J aux_sym_5952 => ?_
      have hJ' : 2 * auxDef_12410 k s * N < aux_sym_377 p 1 J := not_le.1 (Finset.mem_filter.1 aux_sym_5952).2
      have hI := WittMvpolyNs20.mem_of_finset_lem_19 (AuxStruct12.AuxNs4579.aux_le_lem_5831 (ι := ι) (κ := κ) (s := s))
        (AuxStruct12.AuxNs4579.aux_lem_9305 (p := p) i _ (AuxStruct12.AuxNs4579.of_mvpoly_lem_281 (m + 1) z ρ pl i g)) hJ'
      have := aux_mem_lem_796 (aux_le_lem_303 _) hI
          (algHomDef_113 (κ := κ) (φ := Unit) p i (D p (aux_sym_1256.aux_sym_7932 p) J C) * A)
      convert this using 1
      ring
    refine ⟨h_step_50906, ?_⟩
    unfold aux_decl_973
    refine AuxStruct12.AuxNs4579.mem_of_prime_list_lem _ _ (aux_sym_2202 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact aux_sym_2202 _

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxStruct12
  aux_sym_10514.aux_sym_9762 aux_sym_10514.AuxNs4199
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section aux_sym_4681
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → AuxNs265 p}

variable (p dep N y) in
private def submoduleDef_71 (w : aux_sym_4249.AuxNs4096.aux_sym_7815 (AuxNs4792 L V)) :
    Submodule (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) :=
  (submoduleDef_144 p dep N y w).map (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype

private theorem aux_iff_lem_1855 {w : aux_sym_4249.AuxNs4096.aux_sym_7815 (AuxNs4792 L V)} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep} :
    Q ∈ submoduleDef_71 p dep N y w ↔ auxDef_8905 p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem aux_eq_lem_7750 (w w' : aux_sym_4249.AuxNs4096.aux_sym_7815 (AuxNs4792 L V)) :
    submoduleDef_71 p dep N y (w ⊓ w') = submoduleDef_71 p dep N y w ⊔ submoduleDef_71 p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem mem_of_list_lem_5 {w : aux_sym_4249.AuxNs4096.aux_sym_7815 (AuxNs4792 L V)}
    {l : List (aux_sym_4249.AuxNs4096.aux_sym_7815 (AuxNs4792 L V))}
    {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep} (h : Q ∈ submoduleDef_71 p dep N y w)
    (hl : ∀ x ∈ l, Q ∈ submoduleDef_71 p dep N y x) :
    Q ∈ submoduleDef_71 p dep N y (.listDef_3 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := aux_iff_lem_1855.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := aux_iff_lem_1855.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact aux_iff_lem_1855.2 ⟨h1, h2, h3⟩

private theorem mem_of_finset_lem_23 {v : V} {T : Finset L} {θ : ℝ} {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep}
    (h : Q ∈ aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N)
    (hQ : Q ∈ submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) (y v) (aux_sym_5845 T) (θ * N)) :
    Q ∈ submoduleDef_71 p dep N y (.atom (.t v T θ)) :=
  aux_iff_lem_1855.2 ⟨h, hQ⟩
end aux_sym_4681

private theorem coeff_of_prime_lem {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime]
    (y : aux_sym_3628 p L (aux_sym_1256.aux_sym_7932 p)) (l : L)
    (h : 0 < dep l) : aux_sym_79 dep (aux_sym_1256.aux_sym_7932 p) y (X (aux_sym_1010 l h)) =
        C ((y l).coeff 0) + X (aux_sym_1010 l h) := by
  rw [aux_sym_79, ev, aeval_X]
  show ((aux_sym_3628.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) y + aux_sym_3790 p dep (aux_sym_1256.aux_sym_7932 p) :
      aux_sym_3628 p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, coeff_lem_32 l h]
  rfl

private theorem coeff_eq_of_witt_prime_lem_2 {p : ℕ} [Fact p.Prime] {w : AuxNs265 p}
    (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem aux_lem_14409 [AuxNs32] : AuxNs1013 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A aux_sym_2868 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < aux_sym_2524 ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < aux_sym_2524 ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have aux_sym_1384 : aux_sym_240 (κ := κ) (φ := Unit) (s := s) p (m + 1) (aux_sym_2528 p _ _ (X (pl i))) =
      X (aux_sym_1010 _ hm0) ^ p ^ m := by
    rw [aux_sym_2528, aeval_X, map_pow, coeff_lem_32 (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [aux_sym_1384]
  have aux_sym_1596 := fun ω j => aux_mem_lem_1106 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ω := ω) hm0 rfl j
  have h_step_24996 := fun ω j => aux_mem_lem_1106 (p := p) (K := aux_sym_1256.aux_sym_7932 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at h_step_24996
  have h_step_8706 : (X (aux_sym_1010 _ h0) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit (m + 1) s)) ∈ submoduleDef_45 p _ _ 1 k := by
    have := AuxNs2270.aux_mem_lem_382 (h_step_24996 1 1)
    rw [pow_one] at this
    exact aux_le_lem_3160 (by simpa using hk) this
  have h_step_13196 : (X (aux_sym_1010 _ hm0) ^ p ^ m : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit (m + 1) s)) ∈ submoduleDef_45 p _ _
      1 k := by
    have := AuxNs2270.aux_mem_lem_382 (aux_sym_1596 1 1)
    rw [pow_one] at this
    exact aux_le_lem_3160 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (aux_sym_1120 ι (m + 1) s k + 1), aux_sym_79 (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p)
      (mvpolyDef_76 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (aux_sym_1010 _ hm0) ^ p ^ m - X (aux_sym_1010 _ h0)) ∈ submoduleDef_52 p _ _ (aux_sym_5845 (aux_sym_6772 κ i)) 1 := fun g => by
    have aux_sym_2748 : mvpolyDef_76 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : AuxNs265 p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have aux_sym_10172 : mvpolyDef_76 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g)))
        (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : AuxNs265 p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : AuxNs265 p) = ((g (pl i) : ℕ) : AuxNs265 p) :=
        map_natCast _ _
    rw [map_sub, map_pow, coeff_of_prime_lem, coeff_of_prime_lem, aux_sym_2748, aux_sym_10172, add_pow_char_pow, ← map_pow,
        coeff_eq_of_witt_prime_lem_2 hw,
      add_sub_add_left_eq_sub]
    have h1 := AuxNs2270.aux_mem_lem_633 (aux_sym_1596 (aux_sym_5845 (aux_sym_6772 κ i)) 1)
    have h2 := AuxNs2270.aux_mem_lem_633 (h_step_24996 (aux_sym_5845 (aux_sym_6772 κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, aux_sym_5845, ite_eq_left (by simp [aux_sym_6772])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have aux_sym_3129 : mvpolyDef_76 (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (aux_sym_1010 _ hm0) ^ p ^ m : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit (m + 1) s)) =
      U at h_step_13196 iU ⊢
  generalize (X (aux_sym_1010 _ h0) : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit (m + 1) s)) = π at h_step_24996 h_step_8706 iU ⊢
  refine aux_iff_lem_1855.1 ?_
  have aux_sym_1384 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [aux_eq_lem_7750, aux_sym_1384, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h_step_34832 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have h_step_50906 : π ^ j * (U - π) ^ (E - j) * A ∈ aux_sym_8139 p (aux_sym_2524 ι κ Unit (m + 1) s) (aux_sym_1256.aux_sym_7932 p) N :=
    AuxNs2270.aux_mem_lem_1460 (aux_sym_3570 (aux_sym_3570 (aux_mem_lem_1507 h_step_8706 j)
        (aux_mem_lem_1507 (Submodule.sub_mem _ h_step_13196 h_step_8706) _)) hA) (by
      rw [Nat.cast_sub h_step_34832]
      linarith)
  by_cases hj' : (gg + auxDef_12410 k s) * N < j
  · refine Submodule.mem_sup_right (mem_of_finset_lem_23 h_step_50906 ?_)
    rw [aux_sym_3129, aux_eq_lem_5123, mul_assoc]
    refine AuxNs2270.aux_mem_lem_1283 (AuxNs2270.aux_le_lem_303 _)
      (AuxNs2270.aux_mem_lem_2193 (AuxNs2270.aux_mem_lem_633 (h_step_24996 _ j)) ?_) _
    rwa [aux_sym_5845, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have aux_sym_7090 : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDef_71 p _ N
        (mvpolyDef_76 (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (aux_sym_6772 κ i) (2 * auxDef_12410 k s))) := fun g =>
      mem_of_finset_lem_23 h_step_50906 (aux_mem_lem_760 (AuxNs2270.aux_le_lem_303 _) (iU g) (by
        rw [Nat.cast_sub h_step_34832]
        linarith) _ _)
    refine Submodule.mem_sup_left (mem_of_list_lem_5 (aux_sym_7090 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact aux_sym_7090 _

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over

end

end
