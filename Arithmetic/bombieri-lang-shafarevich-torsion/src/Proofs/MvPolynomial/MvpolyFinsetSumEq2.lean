import Proofs.MvPolynomial.MvpolyDetCard

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

namespace AuxNs1259

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem aux_eq_lem_8128 (c : γ → F) (z : AuxNs117 s r φ F) (l : Fin s ⊕ Fin r) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_271 (γ := γ) (φ := φ) l) = z.x l := by
  simp [aux_sym_271, aux_sym_636, auxDef_6660]

theorem aux_eq_lem_9436 (c : γ → F) (z : AuxNs117 s r φ F) (a : Bool) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_4795 (γ := γ) (φ := φ) (s := s) (r := r) a) = z.u a := by
  simp [aux_sym_4795, aux_sym_636, auxDef_6660]

theorem aux_eq_lem_11343 (c : γ → F) (z : AuxNs117 s r φ F) (aux_sym_6589 : z.v false = 1) (a : Bool) :
    aux_sym_636 c (auxDef_6660 z) (size (γ := γ) (φ := φ) (s := s) (r := r) a) = z.v a := by
  cases a <;> simp [size, aux_sym_636, auxDef_6660, aux_sym_6589]

theorem aux_lem_23100 (c : γ → F) (z : AuxNs117 s r φ F) (j : Fin (s + 1)) (f : φ)
    (hb : ∀ q, q.2 < q.1 → z.b j f q = 0) (q : Fin (s + r) × Fin (s + r)) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_10066 (γ := γ) j f q) = z.b j f q := by
  by_cases h : q.1 ≤ q.2
  · simp [aux_sym_10066, aux_sym_636, auxDef_6660, h]
  · simp [aux_sym_10066, h, hb q (lt_of_not_ge h)]

theorem aux_eq_lem_7706 (c : γ → F) (z : AuxNs117 s r φ F) (P : aux_sym_3711 s r φ) (j : Fin (s + 1)) (f : φ)
    (hy : (P.shape f).kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) (i : Fin (s + r)) :
    aux_sym_636 c (auxDef_6660 z) (aux_sym_931 (γ := γ) P j f i) = z.y j f (none, i) := by
  by_cases h : (P.shape f).kind = 1
  · simp [aux_sym_931, aux_sym_636, auxDef_6660, h]
  · simp [aux_sym_931, h, hy h i]

theorem prod_eq_lem_85 [Fintype φ] [DecidableEq φ] (U : auxDef_14162 s r φ → F) (i : auxDef_14162 s r φ) (n : ℕ) :
    ∏ i', U i' ^ aux_sym_227 i n i' = U i ^ n := by
  simp [aux_sym_227, pow_ite]

theorem aux_le_lem_4144 [DecidableEq φ] (i i' : auxDef_14162 s r φ) (n : ℕ) : aux_sym_227 i n i' ≤ n := by
  unfold aux_sym_227; split <;> omega

theorem prod_lem_99 [Fintype φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : aux_sym_758 s r φ → F) (k : auxDef_14162 s r φ → ℕ) (a : Poly 𝓛.γ s r φ)
    (hk : ∀ i, k i ≤ aux_sym_203 g) (hδ : aux_sym_636 c x (aux_decl_360 P 𝓛 g) ≠ 0) :
    aux_sym_636 c x (aux_decl_9 P 𝓛 g k a) / aux_sym_636 c x (aux_decl_360 P 𝓛 g) =
      aux_sym_636 c x a / ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ k i := by
  have hsplit : aux_sym_636 c x (aux_decl_360 P 𝓛 g) =
      (∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ (aux_sym_203 g - k i)) *
        ∏ i, aux_sym_636 c x (auxDef_3914 P 𝓛 i) ^ k i := by
    rw [aux_decl_360, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← pow_add, Nat.sub_add_cancel (hk i)]
  rw [hsplit] at hδ ⊢
  rw [aux_decl_9, map_mul, map_prod, mul_comm (aux_sym_636 c x a)]
  simp only [map_pow]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hδ)

theorem aux_eq_lem_10893 [Fintype φ] (P : aux_sym_3711 s r φ) (𝓛 : AuxNs455 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : aux_sym_758 s r φ → F) (a : Poly 𝓛.γ s r φ)
    (hδ : aux_sym_636 c x (aux_decl_360 P 𝓛 g) ≠ 0) :
    aux_sym_636 c x (aux_decl_9 P 𝓛 g 0 a) / aux_sym_636 c x (aux_decl_360 P 𝓛 g) = aux_sym_636 c x a := by
  rw [prod_lem_99 P 𝓛 g c x 0 a (fun _ => Nat.zero_le _) hδ]
  simp

theorem sum_lem_238 (κ : AuxNs38 (Fin s ⊕ Fin r)) (W g : ℕ) (hκ : κ.auxDef_3529 W) (hW : W ≤ g)
    (hsr : s + r ≤ g) : ∑ l, (κ.e l).natAbs ≤ g * g := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => hκ.1 l
    _ = (s + r) * W := by simp
    _ ≤ g * g := Nat.mul_le_mul hsr hW

theorem aux_sym_9974 (κ : AuxNs38 (Fin s ⊕ Fin r)) (D W g : ℕ) (hκ : κ.auxDef_3529 W) (hD : D ≤ g)
    (hW : W ≤ g) (hsr : s + r ≤ g) : κ.aux_sym_308 D W ≤ 3 * (g * g) + 2 * g + 1 := by
  have hS := sum_lem_238 κ W g hκ hW hsr
  unfold AuxNs38.aux_sym_308
  generalize ∑ l, (κ.e l).natAbs = S at hS ⊢
  generalize κ.kind = k
  fin_cases k <;> simp <;> omega

end AuxNs1259

open AuxNs1259 in
theorem aux_lem_29373 : AuxNs1259 := by
  intro _ h_step_42902 h_step_42791 h_step_6393 s r D W T θ e t g φ _ _ P 𝓛 h_step_10179 F _ c z h_step_34073 hU h_step_4656
  have hδ := h_step_6393 h_step_42902 h_step_42791 s r D W T θ e t g φ P 𝓛 h_step_10179 F c z hU h_step_4656
  dsimp only
  intro j f
  obtain ⟨⟨-, -, -, h_step_3829, h_step_45734, -⟩, -, hsum⟩ := h_step_10179
  obtain ⟨aux_sym_6589, h_step_17833⟩ := h_step_34073
  obtain ⟨hloc, aux_sym_9899, hj⟩ := h_step_17833 f
  have hu : ∀ a, z.u a ≠ 0 := fun a => (hU.2.1 a).1
  have hW : ∀ l, ((P.shape f).e l).natAbs ≤ g := fun l => ((h_step_3829 f).1 l).trans (by omega)
  have aux_sym_4200 : 3 * (g * g) + 3 * g + 1 ≤ aux_sym_203 g := by unfold aux_sym_203; nlinarith
  have hfr := fun k a hk => prod_lem_99 P 𝓛 g c (auxDef_6660 z) k a hk hδ
  have h_step_56140 := fun a => aux_eq_lem_10893 P 𝓛 g c (auxDef_6660 z) a hδ
  have h_step_4518 : ∀ a, aux_sym_636 c (auxDef_6660 z) (auxDef_3914 P 𝓛 (auxDef_10874 a)) = z.u a := fun a => aux_eq_lem_9436 c z a
  have h_step_12736 : ∀ l, aux_sym_636 c (auxDef_6660 z) (auxDef_3914 P 𝓛 (auxDef_620 l)) = z.x l := fun l => aux_eq_lem_8128 c z l
  have h_step_47901 : aux_sym_636 c (auxDef_6660 z) (auxDef_3914 P 𝓛 auxDef_12527) = z.v true := aux_eq_lem_11343 c z aux_sym_6589 true
  refine ⟨fun o => ?_, fun l => ?_, fun i => ?_, fun o => ?_, fun o => ?_⟩
  · cases o with
    | none =>
      show aux_sym_636 c (auxDef_6660 z) (aux_decl_9 P 𝓛 g 0 (aux_sym_4795 (P.shape f).real)) / aux_sym_636 c (auxDef_6660 z) (aux_decl_360 P 𝓛 g) = z.u (P.shape f).real
      rw [h_step_56140, aux_eq_lem_9436]
    | some l =>
      show aux_sym_636 c (auxDef_6660 z) (aux_decl_9 P 𝓛 g (aux_sym_227 (auxDef_10874 (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat)
        (auxDef_7043 P 𝓛 f l)) / aux_sym_636 c (auxDef_6660 z) (aux_decl_360 P 𝓛 g) = z.u' f l
      have hk : ∀ i : auxDef_14162 s r φ, aux_sym_227 (auxDef_10874 (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat i ≤ aux_sym_203 g :=
        fun i => (aux_le_lem_4144 _ _ _).trans (by have := hW l; omega)
      rw [hfr _ _ hk, prod_eq_lem_85, h_step_4518, auxDef_7043, map_mul, map_pow, aux_eq_lem_8128, aux_eq_lem_9436,
        (hloc l).1, mul_div_cancel_left₀ _ (pow_ne_zero _ (hu _))]
  · show aux_sym_636 c (auxDef_6660 z) (aux_decl_9 P 𝓛 g (aux_sym_227 (auxDef_620 (φ := φ) l) 1 + aux_sym_227 (auxDef_10874 (φ := φ) (P.shape f).real)
      (-(P.shape f).e l).toNat) (auxDef_10921 P 𝓛 f l)) / aux_sym_636 c (auxDef_6660 z) (aux_decl_360 P 𝓛 g) = z.t f l
    have hk : ∀ i : auxDef_14162 s r φ, ((aux_sym_227 (auxDef_620 l) 1 + aux_sym_227 (auxDef_10874 (P.shape f).real)
        (-(P.shape f).e l).toNat : auxDef_14162 s r φ → ℕ)) i ≤ aux_sym_203 g := fun i => by
      have h1 := aux_le_lem_4144 (auxDef_620 l) i 1
      have h2 := aux_le_lem_4144 (auxDef_10874 (φ := φ) (P.shape f).real) i (-(P.shape f).e l).toNat
      have := hW l
      simp only [Pi.add_apply]
      omega
    rw [hfr _ _ hk]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_eq_lem_85, h_step_4518, h_step_12736,
      auxDef_10921, map_mul, map_pow, aux_eq_lem_9436, pow_one]
    rw [div_eq_iff (mul_ne_zero (hU.1 l) (pow_ne_zero _ (hu _)))]
    linear_combination (-z.t f l) * (hloc l).1 - z.u (P.shape f).real ^ ((P.shape f).e l).toNat * (hloc l).2
  · show aux_sym_636 c (auxDef_6660 z) (aux_decl_9 P 𝓛 g 0 (aux_sym_931 P j f i)) / aux_sym_636 c (auxDef_6660 z) (aux_decl_360 P 𝓛 g) = z.y j f (none, i)
    rw [h_step_56140, aux_eq_lem_7706 c z P j f (hj j).1 i]
  · cases o with
    | none =>
      show aux_sym_636 c (auxDef_6660 z) (aux_decl_9 P 𝓛 g 0 (size (P.shape f).real)) / aux_sym_636 c (auxDef_6660 z) (aux_decl_360 P 𝓛 g) = z.v (P.shape f).real
      rw [h_step_56140, aux_eq_lem_11343 c z aux_sym_6589]
    | some q =>
      show aux_sym_636 c (auxDef_6660 z) (aux_decl_9 P 𝓛 g 0 (aux_sym_10066 j f q)) / aux_sym_636 c (auxDef_6660 z) (aux_decl_360 P 𝓛 g) = z.b j f q
      rw [h_step_56140, aux_lem_23100 c z j f (hj j).2.1]
  · cases o with
    | none =>
      show aux_sym_636 c (auxDef_6660 z) (aux_decl_9 P 𝓛 g 0 (auxDef_3256 P 𝓛 e t f)) / aux_sym_636 c (auxDef_6660 z) (aux_decl_360 P 𝓛 g) = z.β none f
      rw [h_step_56140, auxDef_3256, map_pow, aux_eq_lem_8128, aux_sym_9899]
    | some j' =>
      show aux_sym_636 c (auxDef_6660 z) (aux_decl_9 P 𝓛 g (auxDef_1022 P D W j' f) (prodDef_51 P 𝓛 D T j' f)) / aux_sym_636 c (auxDef_6660 z) (aux_decl_360 P 𝓛 g) =
        z.β (some j') f
      obtain ⟨-, hb', -, h_step_9445⟩ := hj j'
      have h_step_52772 := aux_sym_9974 (P.shape f) D W g (h_step_3829 f) (by omega) (by omega) (by omega)
      have hG := (h_step_45734 j').1
      have hk : ∀ i, auxDef_1022 P D W j' f i ≤ aux_sym_203 g := fun i => by
        have h1 := aux_le_lem_4144 (auxDef_10874 (φ := φ) (P.shape f).real) i ((P.shape f).aux_sym_308 D W)
        have h2 : (if (P.shape f).real then aux_sym_227 auxDef_12527 (P.G j') else 0) i ≤ P.G j' := by
          split
          · exact aux_le_lem_4144 _ _ _
          · exact Nat.zero_le _
        simp only [auxDef_1022, Pi.add_apply]
        omega
      have aux_sym_8200 : ∏ i, aux_sym_636 c (auxDef_6660 z) (auxDef_3914 P 𝓛 i) ^ auxDef_1022 P D W j' f i =
          z.u (P.shape f).real ^ (P.shape f).aux_sym_308 D W * z.v (P.shape f).real ^ P.G j' := by
        unfold auxDef_1022
        cases hr : (P.shape f).real
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, prod_eq_lem_85, h_step_4518, aux_sym_6589, one_pow,
            mul_one]
        · simp only [↓reduceIte, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_eq_lem_85, h_step_4518,
            h_step_47901]
      have hnum : aux_sym_636 c (auxDef_6660 z) (prodDef_51 P 𝓛 D T j' f) = (∏ l, z.x l) ^ D *
          (∏ i : Fin (s + r) with j'.val ≤ i.val, z.b j' f (i, i)) ^ (T - 2 * P.y j' - 1) := by
        rw [prodDef_51, map_mul, map_pow, map_pow, map_prod, map_prod]
        simp only [aux_eq_lem_8128, aux_lem_23100 c z j' f hb']
      rw [hfr _ _ hk, aux_sym_8200, hnum, ← h_step_9445, mul_assoc,
        mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (hU.2.1 _).2))]

end aux_sym_5167.AuxNs1036
