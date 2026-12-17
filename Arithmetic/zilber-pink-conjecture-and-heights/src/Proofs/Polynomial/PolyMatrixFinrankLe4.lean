import Proofs.Polynomial.PolyMatrixFinrankLe5
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomPrimeEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
open aux_sym_7836 (AuxNs5604 AuxNs34 Eqv aux_sym_3395 aux_sym_10647 aux_sym_3308)
theorem log_le_lem_566 (aux_sym_10311 h_step_53260 c₀ : ℕ) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 aux_sym_10311).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 h_step_53260).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 c₀))) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun d => ∀ (X : ℝ) (r N B : ℕ), 2 ≤ X → ((B + 2 : ℕ) : ℝ) ≤ X → 0 < r → 0 < N → 0 < c₀ →
    Real.log r ≤ X ^ aux_sym_10311 → N ≤ (B + 2) ^ h_step_53260 → Le X (Real.log (r * N * c₀ : ℕ)) d :=
  ⟨_, fun X r N B hX hB aux_sym_6612 n0 c0 hr hN => ((Le.add (i := aux_sym_10311) ⟨hX, Real.log_natCast_nonneg r, hr⟩
    ((Le.aux_sym_10535 (i := 1) ⟨hX, Nat.cast_nonneg _, by rwa [pow_one]⟩ h_step_53260).aux_sym_6 hN)).add (Le.c hX c₀)).aux_decl_157 (Real.log_natCast_nonneg _) (by
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_self (N.cast_nonneg (α := ℝ)), Real.log_le_self (c₀.cast_nonneg (α := ℝ))])⟩
theorem log_le_lem_21 (r₀ h_step_53260 aux_sym_6317 aux_sym_4544 cS : ℕ) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 r₀).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 h_step_53260).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 aux_sym_6317).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 aux_sym_4544).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 cS))))) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun d => ∀ (Z : ℝ) (p B N m N' : ℕ), Le Z p 1 → Le Z (B + 2 : ℕ) 1 → N ≤ (B + 2) ^ h_step_53260 →
    m ≤ p ^ aux_sym_4544 → (N' : ℝ) ≤ (N * p + Real.log (((r₀ * N) ^ (r₀ * N * p) ^ aux_sym_6317) ^ m : ℕ)) ^ cS → Le Z N' d :=
  ⟨_, fun Z p B N m N' hp hB hN hm h =>
    have n := (hB.aux_sym_10535 h_step_53260).aux_sym_6 hN
    have a := (Le.c hp.1 r₀).aux_sym_225 n
    (((n.mul hp).add (((((a.aux_sym_225 hp).aux_sym_10535 aux_sym_6317).aux_sym_225 ((hp.aux_sym_10535 aux_sym_4544).aux_sym_6 hm)).aux_sym_225 a).aux_decl_157 (Real.log_natCast_nonneg _)
      (by rw [← pow_mul]; exact log_le_lem_305 _ _))).pow cS).aux_decl_157 N'.cast_nonneg h⟩
theorem aux_le_lem_1821 (d₀ h_step_53260 cN aux_sym_6792 cH aux_sym_2906 h_step_42461 aux_sym_10316 c aux_sym_2847 aux_sym_519 : ℕ) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 d₀).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 h_step_53260).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 cN).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 aux_sym_6792).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 cH).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 aux_sym_2906).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 h_step_42461).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 aux_sym_10316).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 c).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 aux_sym_2847).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 aux_sym_519))))))))))) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun d => ∀ (Z : ℝ) (p B N N' b f : ℕ), 1 < p → Le Z p 1 → Le Z (B + 2 : ℕ) 1 →
    N ≤ (B + 2) ^ h_step_53260 → Le Z N' d₀ → p ^ b ≤ (N' * p) ^ cN → f ≤ p ^ aux_sym_6792 → ∀ n, n = aux_sym_6792 * (b + 1) → ∀ N₀,
    N₀ = p ^ (2 * n) * N' * p ^ (2 * n) → Le Z ((aux_sym_2906 * aux_sym_6792 * ((2 * n * p + 2) ^ cH + 1) * p ^ (n + 1)) ^ h_step_42461 + N₀ +
      (N₀ + 2) ^ aux_sym_10316 * p ^ c + ((N₀ + 2) ^ aux_sym_10316 + (c + 1) * (f * aux_sym_2847)) + (N * p) ^ aux_sym_519 : ℕ) d :=
  ⟨_, fun Z p B N N' b f h1 hp hB hN h' hb hf n e N₀ e' =>
    have k := Le.c hp.1
    have aux_sym_2030 : Le Z (p ^ n : ℕ) _ := (((((h'.aux_sym_225 hp).aux_sym_10535 cN).aux_sym_6 hb).aux_sym_225 hp).aux_sym_10535 aux_sym_6792).aux_sym_6 (by rw [e, ← pow_succ, ← pow_mul, mul_comm])
    have p2 : Le Z (p ^ (2 * n) : ℕ) _ := (aux_sym_2030.aux_sym_10535 2).aux_sym_6 (by rw [← pow_mul, mul_comm])
    have n0 : Le Z N₀ _ := ((p2.aux_sym_225 h').aux_sym_225 p2).aux_sym_6 e'.le
    have d := (n0.aux_sym_2268 (k 2)).aux_sym_10535 aux_sym_10316
    ((((((((k aux_sym_2906).aux_sym_225 (k aux_sym_6792)).aux_sym_225 ((((((k 2).aux_sym_225 (aux_sym_2030.aux_sym_6 (Nat.lt_pow_self h1).le)).aux_sym_225 hp).aux_sym_2268 (k 2)).aux_sym_10535 cH).aux_sym_2268 (k 1))).aux_sym_225
      ((aux_sym_2030.aux_sym_225 hp).aux_sym_6 (pow_succ p n).le)).aux_sym_10535 h_step_42461).aux_sym_2268 n0).aux_sym_2268 (d.aux_sym_225 (hp.aux_sym_10535 c))).aux_sym_2268
      (d.aux_sym_2268 ((k (c + 1)).aux_sym_225 (((hp.aux_sym_10535 aux_sym_6792).aux_sym_6 hf).aux_sym_225 (k aux_sym_2847))))).aux_sym_2268 ((((hB.aux_sym_10535 h_step_53260).aux_sym_6 hN).aux_sym_225 hp).aux_sym_10535 aux_sym_519)⟩
theorem aux_lem_12455 : auxDef_11358 := by
  rintro S ⟨env, rec, root, aux_sym_886, grp, red, aux_sym_9570, base, rat, aux_sym_8436, aux_sym_2337, tor, pass, aux_sym_6591, theta, -, den, ord, -, aux_sym_4751⟩ aux_sym_8468 hb aux_sym_4973 aux_sym_4070 small
    aux_sym_3679 aux_sym_8841 aux_sym_8275 D aux_sym_10991 aux_sym_947 r₀ hr h2
  obtain ⟨g, c1, ζ, aux_sym_7014, env⟩ := env D aux_sym_10991
  obtain ⟨aux_sym_2847, ζ', hR, aux_sym_619, rec⟩ := rec D aux_sym_10991
  obtain ⟨aux_sym_10075, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, aux_sym_2634, aux_sym_6603⟩ := ring_hom_complex_eq_lem_14 aux_sym_7014 aux_sym_619
  obtain ⟨aux_sym_2906, hY, aux_sym_886⟩ := aux_sym_886 D _ g aux_sym_10991
  obtain ⟨c2, -, grp⟩ := grp D _ g aux_sym_10991
  obtain ⟨aux_sym_10146, h3, aux_sym_9570⟩ := aux_sym_9570 D _ g aux_sym_10991
  obtain ⟨aux_sym_10046, -, base⟩ := base D _ g aux_sym_10991
  obtain ⟨aux_sym_4544, -, rat⟩ := rat D _ g aux_sym_10991
  obtain ⟨aux_sym_6327, -, aux_sym_8436⟩ := aux_sym_8436 D _ g aux_sym_10991
  obtain ⟨aux_sym_6317, -, aux_sym_2337⟩ := aux_sym_2337 D _ g aux_sym_10991
  obtain ⟨aux_sym_4986, -, tor⟩ := tor g.toAuxStruct242
  obtain ⟨aux_sym_6792, hP, pass⟩ := pass D _ g aux_sym_10991
  obtain ⟨aux_sym_9575, -, aux_sym_6591⟩ := aux_sym_6591 D _ g aux_sym_10991
  obtain ⟨h_step_42461, -, ord⟩ := ord D _ g aux_sym_10991
  obtain ⟨aux_sym_6475, -, red⟩ := red D _ g aux_sym_10991
  obtain ⟨aux_sym_7589, -, aux_sym_4973⟩ := aux_sym_4973 D _ g aux_sym_10991
  obtain ⟨h_step_50904, -, aux_sym_4070⟩ := aux_sym_4070 D _ g aux_sym_10991
  obtain ⟨cS, -, small⟩ := small aux_sym_8275 D _ g aux_sym_10991
  obtain ⟨cN, -, aux_sym_3679⟩ := aux_sym_3679 D _ g aux_sym_10991
  obtain ⟨aux_sym_519, -, aux_sym_8841⟩ := aux_sym_8841 D _ g aux_sym_10991
  obtain ⟨aux_sym_10311, aux_sym_8468⟩ := aux_sym_8468 D aux_sym_10991 aux_sym_947 g z aux_sym_2634
  obtain ⟨cH, hb⟩ := hb D aux_sym_10991 aux_sym_947
  obtain ⟨h_step_53260, theta⟩ := theta D
  obtain ⟨aux_sym_10316, den⟩ := den D
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = c1 + aux_sym_2847 + aux_sym_2906 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_6327 + aux_sym_6317 + aux_sym_4986 + aux_sym_6792 + aux_sym_9575 + h_step_42461 + aux_sym_6475 + aux_sym_7589 + h_step_50904 + cS + cN + aux_sym_519 +
    cH + r₀ := ⟨_, rfl⟩
  have := aux_sym_4729.Y.aux_sym_6738.aux_sym_3724 hc0.le
  obtain ⟨d1, aux_sym_8407⟩ := log_le_lem_566 aux_sym_10311 h_step_53260 c0.factorial
  obtain ⟨d2, aux_sym_6691⟩ := log_le_lem_21 r₀ h_step_53260 aux_sym_6317 aux_sym_4544 cS
  obtain ⟨d3, aux_sym_5404⟩ := aux_le_lem_1821 d2 h_step_53260 cN aux_sym_6792 cH aux_sym_2906 h_step_42461 aux_sym_10316 (aux_sym_10075 * (aux_sym_6792 * aux_sym_2847)) aux_sym_2847 aux_sym_519
  refine ⟨aux_sym_10075 * (aux_sym_6792 * aux_sym_2847), d1 + aux_sym_10311 + d3, by positivity, fun y k hη U t B aux_sym_10448 aux_sym_10199 ho gen aux_sym_1596 hB => ?_⟩
  intro X
  have hX : ((B + 2 : ℕ) : ℝ) ≤ X := by
    push_cast
    linarith [ho.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]
  have hX2 : 2 ≤ X := le_trans (by exact_mod_cast Nat.le_add_left 2 B) hX
  have aux_sym_6810 := aux_lem_21089 gen.1.2.2 fun a h => aux_lem_15332 (gen.2.2.1 a h)
  obtain ⟨θ, N, hN, aux_sym_5344⟩ := theta y gen.1.1 t B hB aux_sym_6810
  obtain ⟨r, k₁, aux_sym_1319, aux_sym_6612, aux_sym_10749, aux_sym_8942, fr, aux_sym_8177, aux_sym_8468⟩ := aux_sym_8468 y k hη U t B aux_sym_10199 ho gen aux_sym_1596 hB
  refine ⟨r * N * c0.factorial, k₁, aux_sym_1319, Nat.mul_pos (Nat.mul_pos aux_sym_6612 aux_sym_5344.1.1) c0.factorial_pos,
    (aux_sym_8407 X r N B hX2 hX aux_sym_6612 aux_sym_5344.1.1 c0.factorial_pos aux_sym_8942 hN).up (by omega), fr.trans (Nat.mul_le_mul_right _ (by omega)),
    fun q a b => ((aux_sym_8177 q a b).mul_right _).mul_right _, fun p v u cp nd aux_sym_3939 mk cg aux_sym_5923 => ?_⟩
  haveI := Fact.mk v.hp.1
  have hc : c0 < p := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left _)
  have h_step_7131 : N.Coprime p := (v.hp.1.coprime_iff_not_dvd.2 fun h => nd ((h.mul_left _).mul_right _)).symm
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (aux_sym_6603 _ (aux_sym_3939 z aux_sym_10749)).1
  replace grp := grp p e eg (by omega)
  replace aux_sym_9570 := (aux_sym_9570 p e eg (by omega)).2
  replace aux_sym_6591 := aux_sym_6591 p e eg (by omega)
  replace red := red p e eg (by omega)
  replace aux_sym_4070 := fun γ => aux_sym_4070 p e eg (by omega) r₀ U t y u γ θ N
  have G : aux_sym_5294 e := fun a h => ⟨(aux_sym_9570 a (grp.2.1 h)).1, ((grp.1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : aux_sym_491 e (3 * r₀) aux_sym_2847 aux_sym_10075 := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (aux_sym_6603 _ (aux_sym_3939 z aux_sym_10749)).2, root p⟩
  obtain ⟨Y, aux_sym_886⟩ := aux_sym_886 p e eg (by omega)
  replace pass := pass p e eg (by omega) _ Y aux_sym_886
  obtain ⟨good, aux_sym_8468⟩ := aux_sym_8468 p e eg (fun h => nd ((h.mul_right _).mul_right _)) aux_sym_3939
  obtain ⟨E₀, b₀, γ, aux_sym_6587, bs₀⟩ := base p e eg (by omega) y u good mk
  obtain ⟨E, b, Λ, bs, ap⟩ := aux_sym_8468 _ b₀ γ rfl bs₀
  have hγ := aux_mem_lem_2506 (e := e) bs.2.2.2.1
  obtain ⟨-, rat, aux_sym_7017⟩ := rat p e eg (by omega) _ b γ bs
  have aux_sym_9323 := aux_sym_8436 p e eg (by omega) _ b γ bs
  have cm : ∀ {η j η' j'}, AuxStruct23 _ η j → AuxStruct23 _ η' j' → η * η' = η' * η → j * j' = j' * j := fun a a' h =>
    ((rat _ _ ((rat _ _ a).1 _ _ a').1).1 _ _ ((rat _ _ a').1 _ _ a).1).2.1 h
  have h_step_25618 := aux_eq_lem_14660 aux_sym_5344.2.1 (G γ hγ).1 (eq_of_prime_lem_4 e.v.hp.1 (by omega) aux_sym_6587 (aux_sym_4751 D _ _ y u mk t aux_sym_6810))
  have θy : AuxNs6498.aux_sym_79 θ y = y := aux_lem_19745 gen.1.2.2 fun a h => pow_one θ ▸ ((aux_sym_5344.2.2 1 one_pos).2 a).2 (gen.2.2.1 a h)
  have h_step_50156 : aux_sym_4055 p θ ∈ aux_sym_2902 D p := ⟨N, θ, 1, aux_sym_5344.1, (Matrix.mul_one _).symm, fun M _ _ => ⟨1, one_mem _, aux_sym_2605.2 fun q => by
    rw [show aux_sym_5088 (1 : aux_sym_5527 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, aux_eq_lem_7028]; exact aux_lem_8454 (norm_nonneg _)⟩⟩
  have r1 : aux_sym_22 (⟨y, 1, E⟩ : aux_sym_3628 e) ⟨y, 1, E⟩ := by
    obtain ⟨_, -, -, -, -, _, _, a, -⟩ := bs.2.1
    exact (red.1 _ a.2.1).1
  have h_step_33397 : ∀ i : ℕ, aux_sym_22 (⟨y, 1, E⟩ : aux_sym_3628 e) ⟨y, 1 * aux_sym_4055 p θ ^ i, E⟩ := fun i => by
    obtain ⟨-, -, β, -, e1, -⟩ := id aux_sym_5344.1
    induction i with
    | zero => rwa [pow_zero, Matrix.mul_one]
    | succ i ih => exact (((red.2.1 _ _).2 ih).2.1 ⟨y, _, E * AuxNs6498.aux_decl_38 β⟩ (.inr ⟨N, h_step_7131, θ, aux_sym_5344.1, θy.symm, by simp [pow_succ'],
        by rw [Matrix.mul_assoc, ← aux_eq_lem_12289, e1, aux_eq_lem_8533, Matrix.mul_one]⟩)).aux_sym_288 E
  obtain ⟨h_step_3085, h_step_5200⟩ := aux_sym_7017 _ (aux_sym_9570 _ h_step_50156).2 (h_step_33397 aux_sym_10146)
  obtain ⟨-, -, -, h_step_49861, h_step_14692, -, h_step_22419⟩ := (rat _ _ h_step_5200).2 (Commute.pow_left h_step_25618.symm aux_sym_10146)
  rw [← pow_mul] at h_step_22419
  obtain ⟨η, h_step_17050, h_step_25330, h_step_31012, aux_sym_2271, h_step_24046, h_step_49133, i, h_step_12710⟩ := (aux_sym_2337 p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk aux_sym_6587 aux_sym_10448
    cg).2 t θ N h_step_7131 aux_sym_5344 aux_sym_6810 aux_sym_5923
  obtain ⟨j, sj⟩ := aux_sym_7017 η h_step_17050 h_step_25330
  obtain ⟨-, -, -, m, hm, hm', pp⟩ := (rat η j sj).2 h_step_31012
  have ηθ : η ^ m * aux_sym_4055 p θ ^ (aux_sym_10146 * h_step_49861) = _ * _ := Commute.pow_pow (aux_eq_lem_14660 aux_sym_5344.2.1 (G η h_step_17050).1 h_step_24046) _ _
  have u0 := (rat _ _ pp.1).2 pp.2.1
  have h_step_1923 := (rat _ _ h_step_22419.1).2 h_step_22419.2.1
  classical
  obtain ⟨ϱ, t1, t2, aux_sym_9222⟩ := tor p e.toLoc (congrArg AuxStruct292.toAuxStruct242 eg) (by omega) b {j ^ m, h_step_3085 ^ h_step_49861} (aux_mem_lem_1077 bs.2.2.2.2.2).1 aux_sym_9323.1
    bs.2.2.1 (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨u0.1, aux_sym_9323.2 _ _ pp, u0.2.1, u0.2.2.1, ⟨trivial, cm pp.1 h_step_22419.1 ηθ⟩, pp.2.2⟩,
        h_step_1923.1, aux_sym_9323.2 _ _ h_step_22419, h_step_1923.2.1, h_step_1923.2.2.1, ⟨cm h_step_22419.1 pp.1 ηθ.symm, trivial⟩, h_step_22419.2.2⟩)
  have aux_sym_8421 := aux_sym_9222 _ (Finset.mem_insert_self _ _)
  have aux_sym_9739 := aux_sym_9222 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨B₀, hB₀⟩ := aux_decl_977 (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, aux_sym_6886⟩ := pass ⊤ _ b γ ϱ B₀ bs (aux_mem_lem_1077 bs.2.2.2.2.2).2 t1 t2 hB₀
  obtain ⟨c, x, h, a1, a2⟩ := aux_sym_6886.unit
  have aux_sym_5578 := (G.aux_decl_130 (aux_mem_lem_2506 aux_sym_6886.on.1)).1
  obtain ⟨𝔱, δ₀, d₀, mt, i0, c₀, aux_sym_5270, e0, -, aux_sym_1305, -, ta, h_step_38304⟩ := aux_sym_6591 Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (aux_sym_6886.fix _ _ pp aux_sym_8421) (aux_sym_2271.pow hm)
  obtain ⟨δ', i', -, e'⟩ := aux_sym_6886.aux_eq_lem_11491 R (by omega) mt
  obtain ⟨θ', h_step_23956⟩ := aux_lem_15327 (aux_sym_6886.fix _ _ h_step_22419 aux_sym_9739) aux_sym_5578 (ta _ h_step_22419.1.1 ηθ.symm)
  obtain ⟨tg, -, aux_sym_8463⟩ := aux_sym_4070 γ Z.a 𝔱 Z.y δ' _ hr.out h2 (by omega) gen mk aux_sym_6587 cg aux_sym_5923 aux_sym_5344 aux_sym_6886.on.1 mt (ta γ hγ pp.2.1.symm)
    (Nat.mul_pos aux_sym_6886.frob.1 hR) i' e' ⟨_, θ', Nat.mul_pos h3 h_step_14692, h_step_23956⟩
  have n0 := (h_step_49133.pow m).1
  obtain ⟨η₁, j₁, q, N', p1, a₁, n1, s1, g1, sp⟩ := small p e eg (by omega) _ b γ θ N Z.a 𝔱 δ₀ _ (i * m) bs h_step_7131 aux_sym_5344.1 θy h_step_25618.symm tg i0
    aux_sym_1305 n0 (aux_lem_4247 aux_sym_5578 (aux_lem_12701 aux_sym_6886.on.1) c₀ (aux_lem_25016 aux_sym_5270) e0 (h_step_49133.pow m)) (by
      obtain ⟨l, hl⟩ : ((r₀ * N) ^ i) ^ m ∣ (((r₀ * N) ^ (r₀ * N * p) ^ aux_sym_6317) ^ m) ^ (i * m) := by
        rw [← pow_mul]
        exact pow_dvd_pow_of_dvd ((dvd_pow_self _ (pow_pos (Nat.mul_pos (Nat.mul_pos hr.out.pos aux_sym_5344.1.1) e.v.hp.1.pos) _).ne').trans
          (dvd_pow_self _ hm.ne')) _
      have := aux_sym_10647.mul (aux_lem_29958 aux_sym_5578 (aux_lem_12701 aux_sym_6886.on.1) c₀ (aux_lem_25016 aux_sym_5270) e0 (h_step_12710.pow m)) (k := l)
        (Nat.pos_of_mul_pos_left (hl ▸ pow_pos n0 _))
      rwa [mul_comm, ← hl] at this)
  have u1 := (rat _ _ p1.1).2 p1.2.1
  have aux_sym_7625 := (h_step_38304 ϱ t1 aux_sym_8421).2 j₁ p1.1.2.1 u1.2.1 (cm p1.1 pp.1 ((tg.2.2 _ p1.1.1).2 _ pp.1.1 a₁ (ta _ pp.1.1 rfl)))
  obtain ⟨h_step_7904, δ₁, d₁, m1, aux_sym_7635, c₁, aux_sym_5336, e1, e2, -, -, -, h_step_36229⟩ := aux_sym_6591 Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (aux_sym_6886.fix _ _ p1 aux_sym_7625) g1
  obtain ⟨wn, h_step_25787, aux_sym_1493, t8⟩ := aux_sym_4973 p e eg (by omega) U t Λ _ b γ η₁ j₁ ϱ gen ap bs p1 (aux_sym_8463 _ p1.1.1 a₁).1 (aux_sym_8463 _ p1.1.1 a₁).2 t1 t2 aux_sym_7625
    (h_step_36229 ϱ t1 aux_sym_7625).1
  obtain ⟨h_step_52955, B₁, t9, t10, hB₁, hB₂⟩ := aux_sym_3679 p e eg (by omega) Λ h_step_25787 j₁ u1.1 Z.E δ₁ Z.y N' aux_sym_1493 (t8 _ aux_sym_7625)
    (h_step_36229 h_step_25787 (aux_lem_26796 aux_sym_1493) (t8 _ aux_sym_7625)).1 (by
      rw [Matrix.rank, LinearMap.range_eq_top.2 (a1.aux_lem_245 a2.1), finrank_top, Module.finrank_fin_fun]) e2 m1.1.1
    (aux_lem_12350 aux_sym_5336 (aux_lem_29958 aux_sym_5578 (aux_lem_12701 aux_sym_6886.on.1) c₁ (aux_lem_25016 aux_sym_5336) e1 n1)) (aux_lem_19745 m1.1.2.2 aux_sym_7635.2.2)
  have h_step_28617 : aux_sym_4055 p θ ^ (aux_sym_10146 * h_step_49861) * η₁ = _ * _ := Commute.pow_left ((tg.2.2 _ p1.1.1).1.2 a₁).2.symm _
  clear h_step_36229 e2 e1 aux_sym_5336 c₁ aux_sym_7635 m1 aux_sym_8463 tg h_step_23956 e' i' h_step_38304 ta aux_sym_1305 e0 aux_sym_5270 c₀ i0 mt aux_sym_5578 a1 a2 a₁ aux_sym_6886
  obtain ⟨f, h₁, Q, Z, Δ, aux_sym_6886⟩ := pass Λ _ b γ h_step_52955 B₁ bs (aux_mem_lem_1077 wn).2 t9 (t10 _ (t8 _ t2)) hB₂
  obtain ⟨c, x, h, a1, a2⟩ := aux_sym_6886.unit
  have aux_sym_5578 := (G.aux_decl_130 (aux_mem_lem_2506 aux_sym_6886.on.1)).1
  obtain ⟨𝔱, δ₂, d₂, mt, aux_sym_4725, c₂, aux_sym_5555, e0, -, -, rk, ta, -⟩ := aux_sym_6591 Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (aux_sym_6886.fix _ _ p1 (t10 _ (t8 _ aux_sym_7625))) g1
  obtain ⟨θ', h_step_32873, aux_sym_7857⟩ := aux_lem_15327 (aux_sym_6886.fix _ _ h_step_22419 (t10 _ (t8 _ aux_sym_9739))) aux_sym_5578 (ta _ h_step_22419.1.1 h_step_28617)
  obtain ⟨x, hx, w, w', E', kw, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y U t Λ _ b γ h_step_52955 _ f h₁ Q Z Δ _ hY hP aux_sym_886 gen ap bs wn aux_sym_6886
    (hb p e.v _ (by omega))
  obtain ⟨α, β, a, b', aux_sym_7858, aux_sym_755, dα, aux_sym_10896, aux_sym_6595, aux_sym_8537, mt', h_step_11456, δ, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654⟩ := aux_sym_6886.aux_sym_7902 R G (by omega) hR bs.2.2.2.1 mt
    (ta γ hγ p1.2.1.symm) mv (aux_sym_6792 * aux_sym_2847)
  have tr : ∀ {z η}, aux_sym_4055 p z * Z.a = Z.a * η → aux_sym_4055 p (β * z * α) * w'⁻¹ = w'⁻¹ * η := fun h => by
    rw [aux_eq_lem_7517, aux_eq_lem_7517, Matrix.mul_assoc, ← aux_sym_10896, Matrix.mul_assoc, h, aux_sym_10896, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← aux_eq_lem_7517, aux_sym_7858,
      aux_eq_lem_7028, Matrix.one_mul]
  have aux_sym_8197 : w'⁻¹⁻¹ = w' := inv_eq_right_inv aux_sym_6595
  have tγ := (h_step_11456 γ).1 (ta γ hγ p1.2.1.symm)
  have i0 := aux_sym_4725.map a b' aux_sym_7858 aux_sym_755
  have n0 := aux_sym_10647.aux_lem_11440 (aux_sym_10647.aux_lem_11440 (aux_sym_10647.aux_decl_130 dα aux_sym_7858) (aux_lem_29958 aux_sym_5578 (aux_lem_12701 aux_sym_6886.on.1) c₂ (aux_lem_25016 aux_sym_5555) e0 n1)) dα
  have h_step_34343 : D.n ≤ (minpoly ℚ (β * δ₂ * α)).natDegree - 1 + Module.finrank ℚ (𝔱.map β.mulVecLin) := by
    have h4 := poly_le_lem_27 aux_sym_6595 (tr e0) q
    have h5 := Submodule.finrank_map_le α.mulVecLin (𝔱.map β.mulVecLin)
    rw [← Submodule.map_comp, ← mulVecLin_mul, aux_sym_755, mulVecLin_one, Submodule.map_id] at h5
    exact rk.trans (Nat.add_le_add (sp.trans (Nat.sub_le_sub_right h4 1)) h5)
  have aux_sym_9054 := fun δ N' i => den _ x _ δ _ N' mt' i0 i n0 h_step_34343
  have hF := Nat.mul_pos aux_sym_6886.frob.1 hR
  obtain ⟨tg, h_step_23122, -⟩ := aux_sym_4070 γ w'⁻¹ _ x (δ ^ (f * aux_sym_2847)) (aux_sym_10075 * (aux_sym_6792 * aux_sym_2847) * (f * aux_sym_2847)) hr.out h2 (by omega) gen mk aux_sym_6587 cg aux_sym_5923 aux_sym_5344
    ((grp.1 _ (.inr ⟨3, rfl⟩)).2 _ kw).2.1 mt' (fun z h => by rw [aux_sym_8197, ← mulVec_mulVec, tγ z h, mulVec_mulVec, aux_sym_6595, one_mulVec])
    (by positivity) (g2.pow _) (by
      rw [← Matrix.one_mul (aux_sym_4055 p _), ← aux_sym_6595, Matrix.mul_assoc _ w', aux_sym_10718, Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.1 aux_sym_6595,
        Matrix.mul_one]) ⟨_, _, Nat.mul_pos h3 h_step_14692, h_step_32873.map a b' aux_sym_7858 aux_sym_755, tr aux_sym_7857⟩
  rw [aux_sym_8197] at h_step_23122
  obtain ⟨⟨s1', aux_sym_4813⟩, s2⟩ := aux_sym_8841 p e eg (by omega) _ b γ u t θ N w w' _ U x bs mk aux_sym_6587 h_step_7131 aux_sym_5344 aux_sym_6810 lw tg hx h_step_23122 fun M l => (st M l).1.2
  have aux_sym_5944 : 2 ≤ X + p := le_add_of_le_of_nonneg hX2 p.cast_nonneg
  have lp : Le (X + p) p 1 := ⟨aux_sym_5944, p.cast_nonneg, by rw [pow_one]; linarith⟩
  have h_step_35810 : Le (X + p) (B + 2 : ℕ) 1 := ⟨aux_sym_5944, Nat.cast_nonneg _, by rw [pow_one]; exact le_add_of_le_of_nonneg hX p.cast_nonneg⟩
  refine ⟨_, _, x, w, _, _, δ, of_poly_finrank_lem
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ aux_sym_6587 lw (G.aux_decl_130 hγ).1 (fun q => (aux_lem_12701 bs.2.2.2.1 q).2) aux_sym_6595 aux_sym_8537 mt' tγ i0 n0
    (aux_sym_9054 _ 1 i0).2.1 ⟨(aux_sym_9054 _ 1 i0).1, h_step_34343⟩ (fun δ N' i => (aux_sym_9054 δ N' i).2.2) g2 aux_sym_8244 hF aux_sym_10718 aux_sym_1654
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ ?_⟩) ?_ ?_ ?_, ?_,
    (aux_sym_5404 _ p B N N' B₁ f e.v.hp.1.one_lt lp h_step_35810 hN (aux_sym_6691 _ p B N m N' lp h_step_35810 hN hm' s1) hB₁ aux_sym_6886.frob.2.1 _ rfl _ rfl).up (by omega),
    ⟨s1', fun N g a b c d f => (aux_sym_4813 N g a b c d f).trans (Nat.cast_le.2 (Nat.le_add_left _ _))⟩, s2⟩
  iterate 4 omega
  rw [mul_comm aux_sym_10075]
  exact ((mul_dvd_mul_right aux_sym_6886.frob.2.2.1 aux_sym_2847).trans (aux_lem_16213 hR)).trans ((dvd_mul_right _ _).trans (aux_lem_16213 hT))
end aux_sym_6671.aux_sym_4504
