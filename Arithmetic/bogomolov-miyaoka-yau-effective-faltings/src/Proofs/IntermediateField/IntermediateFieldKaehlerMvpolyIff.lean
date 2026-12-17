import Proofs.Scheme.SchemeIntermediateFieldNumberField34
import Proofs.Scheme.SchemeIntermediateFieldKaehlerIff

noncomputable section
namespace aux_sym_5167.AuxNs99.aux_sym_5586
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126

namespace AuxNs4240

theorem aux_sym_226 {Ω : Type} [Field Ω] {μ ν ν' a b a' b' G : Ω} {k k' : ℕ} (m : μ ≠ 0) (n : ν ≠ 0) (n' : ν' ≠ 0) :
    1 * ((μ ^ k * ν * a) ^ k' * (ν' * b') ^ k) = G * ((ν * b) ^ k' * (μ ^ k' * ν' * a') ^ k) ↔
      1 * (a ^ k' * b' ^ k) = G * (b ^ k' * a' ^ k) := by
  rw [← mul_right_inj' (a := μ ^ (k * k') * ν ^ k' * ν' ^ k) (b := 1 * (a ^ k' * b' ^ k)) (by positivity)]
  refine Eq.congr ?_ ?_ <;> ring

variable {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
  {n₁ n₂ n₃ n₄ k k' : ℕ} {A : ∀ n, Fin n₁ → L n} {B : ∀ n, Fin n₂ → L n} {A' : ∀ n, Fin n₃ → L n}
  {B' : ∀ n, Fin n₄ → L n}

theorem aux_decl_44 (hl : ringHomEventuallyDef 𝒰 ℓ) {b : ∀ n, Set (L n)} (h : ∀ n, Le (b n) k k' 1 (A n) (B n) (A' n) (B' n)) :
    Le {G | ∃ w, G = ℓ w ∧ ∀ᶠ n in 𝒰, w n ∈ b n} k k' 1 (fun i => ℓ fun n => A n i) (fun i => ℓ fun n => B n i)
      (fun i => ℓ fun n => A' n i) (fun i => ℓ fun n => B' n i) := by
  choose j i G h1 h2 using h
  obtain ⟨⟨j₀, i₀⟩, e⟩ : ∃ c, ∀ᶠ n in 𝒰, (j n, i n) = c :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun n => ⟨_, rfl⟩)
  refine ⟨j₀, i₀, fun a c => ⟨ℓ fun n => G n a c, ⟨_, rfl, .of_forall fun n => h1 n a c⟩, ?_⟩⟩
  simp only [one_mul, ← map_pow, ← map_mul] at h2 ⊢
  refine (SchemeIntermediateFieldNs6.aux_iff_lem_34 hl).2 (e.mono fun n e => ?_)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact h2 n a c

theorem up (hl : ringHomEventuallyDef 𝒰 ℓ) {b : ∀ n, Set (L n)} {c : Set Ω} (hc : ∀ w, ℓ w ∈ c → ∀ᶠ n in 𝒰, w n ∈ b n)
    (h : Le c k k' 1 (fun i => ℓ fun n => A n i) (fun i => ℓ fun n => B n i) (fun i => ℓ fun n => A' n i)
      (fun i => ℓ fun n => B' n i)) : ∃ n, Le (b n) k k' 1 (A n) (B n) (A' n) (B' n) := by
  obtain ⟨j, i, h⟩ := h
  have : ∀ a c, ∀ᶠ n in 𝒰, ∃ G ∈ b n, 1 * (A n a ^ k' * B' n c ^ k) = G * (B n j ^ k' * A' n i ^ k) := fun a c => by
    obtain ⟨G, g1, g2⟩ := h a c
    obtain ⟨G, rfl⟩ := hl.1 G
    simp only [one_mul, ← map_pow, ← map_mul] at g2 ⊢
    filter_upwards [hc G g1, (SchemeIntermediateFieldNs6.aux_iff_lem_34 hl).1 g2] with n u v using ⟨_, u, v⟩
  obtain ⟨n, hn⟩ := (eventually_all.2 fun a => eventually_all.2 (this a)).exists
  exact ⟨n, j, i, hn⟩

theorem trans {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {x y z : Ω} (h : IsAlgebraic K⟮x⟯ y)
    (h' : IsAlgebraic K⟮y⟯ z) : IsAlgebraic K⟮x⟯ z := by
  have le : K⟮y⟯ ≤ (algebraicClosure K⟮x⟯ Ω).restrictScalars K := adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 h)
  have : IsAlgebraic (algebraicClosure K⟮x⟯ Ω) z :=
    h'.ringHom_of_comp_eq (inclusion le).toRingHom (RingHom.id Ω) (RingHom.injective _) rfl
  exact this.restrictScalars _

end AuxNs4240

open SchemeIntermediateFieldNs6 AuxNs4240 in
theorem aux_lem_12348 (h : AuxStruct95) : aux_sym_5586.aux_sym_388 := by
  classical
  intro Φ Φ'
  by_contra! H
  choose E L _ _ _ _ _ d S S' g g' le β hβ no using fun n : ℕ => H ⟨n.factorial, n.factorial_pos⟩
  let 𝒰 := hyperfilter ℕ
  obtain ⟨⟨K, _, e, he⟩, -⟩ := aux_sym_6007.fld_1732 𝒰 E
  obtain ⟨⟨Ω, _, ℓ, hl⟩, m⟩ := aux_sym_6007.fld_1732 𝒰 L
  obtain ⟨c0, ψ, hψ⟩ := m E K Ω e ℓ (fun k => algebraMap _ _) he hl
  have := c0 fun _ => inferInstance
  let _ := ψ.toAlgebra
  have := h.fld_1502 𝒰 E K e he fun _ => inferInstance
  obtain ⟨δ, hδ⟩ := h.fld_869 𝒰 E L K Ω e ℓ he hl hψ d
  have key : ∀ (Φ : AuxStruct308) (S : ∀ n, AuxNs421 Φ (d n)) (T : AuxNs421 Φ δ), (∀ n, adjoin (E n) (aux_sym_77 (S n).q) = ⊤) →
      schemeRingHomEventuallyDef 𝒰 ℓ (fun n => (S n).q) T.q → ∃ (N : ℕ) (x : ∀ n, L n) (s : Finset Ω), δ (ℓ x) ≠ 0 ∧
        aux_sym_77 T.q ⊆ adjoin K (s : Set Ω) ∧ (∀ z ∈ s, IsAlgebraic K⟮ℓ x⟯ z) ∧ ∀ᶠ n in 𝒰, Transcendental (E n) (x n) ∧
          FiniteDimensional (E n)⟮x n⟯ (L n) ∧ finrank (E n)⟮x n⟯ (L n) ≤ N := fun Φ S T g lim => by
    obtain ⟨O, u, N, h_step_53953, hO⟩ := h.fld_1488 Φ _ T.smooth
    obtain ⟨x, x1, aux_sym_9368, -, s, aux_sym_9616, aux_sym_647⟩ := hO K Ω δ T h_step_53953
    obtain ⟨x, rfl⟩ := hl.1 x
    refine ⟨N, x, s, aux_sym_9368, aux_sym_9616, aux_sym_647, ?_⟩
    filter_upwards [(lim.1 O).1 h_step_53953, (lim.2 _ _).1 x1] with n a b
    obtain ⟨y, aux_sym_2778, y2, h_step_28263, -⟩ := hO _ _ _ (S n) a
    obtain rfl := aux_lem_361 b aux_sym_2778
    exact ⟨(h.fld_47 _ _ _ _ y2).1, h_step_28263 (g n)⟩
  obtain ⟨T, lim, aux_sym_6470, aux_sym_1948⟩ := h.fld_919 𝒰 E L K Ω e ℓ he hl hψ Φ d δ S hδ
  obtain ⟨T', lim', h_step_23696, h_step_24914⟩ := h.fld_919 𝒰 E L K Ω e ℓ he hl hψ Φ' d δ S' hδ
  obtain ⟨N, x, s, x0, s1, s2, ev⟩ := key Φ S T g lim
  obtain ⟨N', x', s', -, s1', s2', aux_sym_6025⟩ := key Φ' S' T' g' lim'
  obtain ⟨tr, sub⟩ := h.fld_47 K Ω δ _ x0
  have alg : IsAlgebraic K⟮ℓ x⟯ (ℓ x') := by
    have : ∀ n, ∃ G : MvPolynomial (Fin 2) (E n), (G ≠ 0 ∧ G.totalDegree ≤ 2 * max N N') ∧ ((∀ j,
        Transcendental (E n) (![x, x'] j n) ∧ FiniteDimensional (E n)⟮![x, x'] j n⟯ (L n) ∧
        finrank (E n)⟮![x, x'] j n⟯ (L n) ≤ max N N') → MvPolynomial.aeval (fun j => ![x, x'] j n) G = 0) := fun n => by
      by_cases c : ∀ j, Transcendental (E n) (![x, x'] j n) ∧ FiniteDimensional (E n)⟮![x, x'] j n⟯ (L n) ∧
        finrank (E n)⟮![x, x'] j n⟯ (L n) ≤ max N N'
      · obtain ⟨G, a1, a2, a3⟩ := aux_sym_6007.fld_819 _ _ _ _ c
        exact ⟨G, ⟨a1, a2⟩, fun _ => a3⟩
      · exact ⟨1, ⟨one_ne_zero, by simp⟩, fun c' => (c c').elim⟩
    choose G g1 g2 using this
    obtain ⟨G', a1, -, -, aux_sym_6438⟩ := aux_sym_6007.fld_279 𝒰 E L K Ω e ℓ he hl hψ _ G g1
    refine ((aux_sym_6007.fld_694 K Ω 0 (fun i => ℓ (![x, x'] i)) G').2 0 tr).1 a1 ((aux_sym_6438 _).trans ((hl.2 _).2 ?_)) 1
    filter_upwards [ev, aux_sym_6025] with n a b
    exact g2 n (Fin.forall_fin_two.2 ⟨⟨a.1, a.2.1, a.2.2.trans (le_max_left _ _)⟩, b.1, b.2.1,
      b.2.2.trans (le_max_right _ _)⟩)
  obtain ⟨M, d₀, fn, sM, hd⟩ := sub (s ∪ s') fun z hz => (Finset.mem_union.1 hz).elim (s2 z) fun a => trans alg (s2' z a)
  rw [Finset.coe_union, Set.union_subset_iff] at sM
  obtain ⟨R, ν, n0, aux_sym_4330, aux_sym_8628⟩ := h.fld_2152 K Ω Φ δ T M d₀ _ (s1.trans (adjoin_le_iff.2 sM.1)) hd
  obtain ⟨R', ν', h_step_50395, h_step_42804, h_step_8935⟩ := h.fld_2152 K Ω Φ' δ T' M d₀ _ (s1'.trans (adjoin_le_iff.2 sM.2)) hd
  obtain ⟨U, hU, hq⟩ := aux_sym_6007.fld_2184 𝒰 L Ω ℓ β hl hβ
  have main := h.fld_2139 K M Φ Φ' d₀ R R' (fun O hO => by
    obtain ⟨P, p1, p2⟩ := h.fld_2432 𝒰 E L K Ω e ℓ he hl hψ (fun _ => inferInstance) this M fn O hO
    obtain ⟨j, i, c⟩ := aux_decl_44 hl fun n => le n (P n) (p1 n)
    simp only [← aux_sym_6470, ← aux_sym_1948, ← h_step_23696, ← h_step_24914, aux_sym_4330, aux_sym_8628, h_step_42804, h_step_8935, aux_sym_226 x0 n0 h_step_50395] at c
    refine ⟨j, i, fun a b => ?_⟩
    obtain ⟨_, ⟨w, rfl, aux_sym_3055⟩, aux_sym_2416⟩ := c a b
    by_cases z : R.B j ^ Φ'.k * R'.A i ^ Φ.k = 0
    · refine ⟨0, zero_mem _, Subtype.ext ?_⟩
      have := congrArg Subtype.val z
      push_cast at this ⊢
      rw [aux_sym_2416, this, mul_zero, zero_mul]
    · refine ⟨_, p2 _ w ?_ aux_sym_3055, (div_mul_cancel₀ _ z).symm⟩
      have : ((R.B j ^ Φ'.k * R'.A i ^ Φ.k : M) : Ω) ≠ 0 := by simpa using z
      push_cast at this ⊢
      rw [aux_sym_2416, mul_div_cancel_right₀ _ this]) (U.comap (algebraMap M Ω)) fun q => by
    rw [ValuationSubring.mem_comap, map_ratCast, Rat.cast_def, div_eq_mul_inv]
    exact mul_mem (intCast_mem U q.num) (hq q.den)
  refine (up hl (c := U) (fun w hw => ?_) ?_).elim no
  · obtain ⟨N, hN⟩ := (hU w).1 hw
    filter_upwards [hN, (eventually_ge_atTop (N : ℕ)).filter_mono Nat.hyperfilter_le_atTop] with n a b
    obtain ⟨c, hc⟩ : N ∣ ⟨n.factorial, n.factorial_pos⟩ := PNat.dvd_iff.2 (Nat.dvd_factorial N.2 b)
    exact hc ▸ (hβ n).mono _ _ a
  · obtain ⟨j, i, c⟩ := main
    refine ⟨j, i, fun a b => ?_⟩
    obtain ⟨G, g1, g2⟩ := c a b
    simp only [← aux_sym_6470, ← aux_sym_1948, ← h_step_23696, ← h_step_24914, aux_sym_4330, aux_sym_8628, h_step_42804, h_step_8935, aux_sym_226 x0 n0 h_step_50395]
    exact ⟨G, g1, by exact_mod_cast g2⟩

end aux_sym_5167.AuxNs99.aux_sym_5586
