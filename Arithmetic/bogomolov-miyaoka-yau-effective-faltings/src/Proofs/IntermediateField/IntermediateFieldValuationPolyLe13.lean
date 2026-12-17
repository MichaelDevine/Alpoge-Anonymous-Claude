import Proofs.IntermediateField.IntermediateFieldValuationPolyLt3
import Proofs.General.AuxDefs39

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs3036
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L] {m : ℕ}
  {Q : Fin m → aux_sym_360 K L} {R : Subring K} {c : AuxStruct121 K L m}

omit [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] in
theorem aux_lem_21301 {S : Subring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ S) (hφ : c.φ ∈ S) (hz : c.z ∈ S)
    (hh : (c.val c.h)⁻¹ ∈ S) : c.ring R ≤ S := aux_lem_7105.2 ⟨hc, by rintro _ (rfl | rfl | rfl) <;> assumption⟩

omit [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] in
theorem aux_mem_lem_2766 : c.φ ∈ c.ring R ∧ c.z ∈ c.ring R ∧ (c.val c.h)⁻¹ ∈ c.ring R :=
  ⟨aux_sym_6336 (by simp), aux_sym_6336 (by simp), aux_sym_6336 (by simp)⟩

theorem poly_coeff_eq_lem_21 (h : polyRingHomAlgHomDef_13) (g : c.aux_sym_8606 R Q) {y : L} (hy : y ∈ c.ring R) :
    ∃ (n : ℕ) (p : K[X][Y]), (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = c.val c.h ^ n * y := by
  obtain ⟨-, -, h₁, h₂, -⟩ := h K L m Q R c g
  obtain ⟨n, hn⟩ := (h₂ y).1 hy
  obtain ⟨p, -, hp⟩ := (h₁ _).1 hn
  exact ⟨n, p, hp⟩

omit [CharZero K] in
theorem aux_lem_24376 (A : Subring L) (hc : ∀ a, algebraMap K L a ∈ A) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : aux_sym_360 K L, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : L) < 1 :=
  le_of_ideal_subalgebra_lem ⟨A.toSubsemiring, hc⟩ I h0 h1

theorem of_subring_lem_6 (h : AuxStruct146) (g : c.aux_sym_8606 ⊤ Q) (le : aux_sym_2147 (⊤ : Subring K) c.φ ≤ c.ring ⊤) :
    c.aux_decl_873 ⊤ := by
  by_contra n
  have hc : ∀ a, algebraMap K L a ∈ c.ring ⊤ := fun a => alg_hom_mem_of_subring_lem trivial
  have mem : ∀ p, c.val p ∈ c.ring ⊤ := fun p =>
    aux_mem_lem_1421 (R := ⊤) (fun a _ => hc a) aux_mem_lem_2766.1 aux_mem_lem_2766.2.1 fun _ _ => trivial
  obtain ⟨h₁, h₂, -⟩ := h.aux_sym_452 K L m Q ⊤ c g
  obtain ⟨P, hP, hI⟩ := aux_lem_24376 (c.ring ⊤) hc (Ideal.span {⟨_, mem (aux_decl_278 c.G)⟩, ⟨_, mem (derivative c.G)⟩})
    (fun e => h₂ (congrArg Subtype.val (Ideal.span_eq_bot.1 e ⟨_, mem (derivative c.G)⟩ (by simp)))) fun e => by
      obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 e)
      exact n ⟨a, a.2, b, b.2, congrArg Subtype.val e⟩
  have hφ := hP _ aux_mem_lem_2766.1
  refine of_poly_lem_240 P hφ (hP _ aux_mem_lem_2766.2.1) g.tr h₁ (fun y hy => ?_)
    (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp))) (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp)))
  obtain ⟨w, e, hw⟩ := aux_lem_29426 g.tr P hφ hy
  have cl := (h.closure K L ⊤ (fun _ => trivial) c.φ g.tr).2.2.2.1
  obtain ⟨n, q, -, hq⟩ := poly_coeff_eq_lem_21 h.aux_sym_452 g (le ((cl w).2 fun P l => (hw P l).1))
  obtain ⟨n', p, -, hp⟩ := poly_coeff_eq_lem_21 h.aux_sym_452 g (le ((cl _).2 fun P l => (hw P l).2))
  have u : P.1 (c.val c.h) = 1 := le_antisymm (hP _ (mem _)) (by
    have := hP _ aux_mem_lem_2766.2.2
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at this)
  unfold AuxStruct121.val at *
  exact ⟨c.h ^ n * p, c.h ^ n' * q, by simp only [map_mul, map_pow, hq, u, e, one_pow, mul_one],
    by simp only [map_mul, map_pow, hq, hp]; ring⟩

variable {W : ValuationSubring K} (V : AuxNs5 L W)

omit [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] in
def ringHomSubringDef_10 {S : Subring L} (h : S ≤ V.V.toSubring) : S →+* V.auxDef_206 :=
  (residue V.V).comp (S.subtype.codRestrict V.V fun a => h a.2)

omit [IsAlgClosed K] [CharZero K] [aux_sym_6047 K L] in
theorem eq_of_subring_lem_2 {S : Subring L} (h : S ≤ V.V.toSubring) (a : S) : ringHomSubringDef_10 V h a = V.aux_sym_27 a :=
  (V.aux_eq_lem_3681 (h a.2)).symm

theorem aux_iff_lem_231 {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : x ∈ U) :
    U.valuation x = 1 ↔ ¬ U.valuation x < 1 := by rw [not_lt, ((U.valuation_le_one_iff x).2 h).ge_iff_eq]

theorem aux_mem_lem_2751 {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : U.valuation x = 1) : x⁻¹ ∈ U :=
  (U.valuation_le_one_iff _).1 (by simp [h])

theorem aux_lem_415 (h : AuxStruct146) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} (hV : V ∈ aux_decl_481 W φ)
    (cs : Finset (AuxStruct121 K L m)) (hc : ∀ c ∈ cs, c.φ = φ ∧ c.aux_sym_8606 W.toSubring Q ∧ c.z ∈ aux_sym_2147 W.toSubring φ ∧
      aux_sym_2147 W.toSubring φ ≤ c.ring W.toSubring ∧ c.aux_decl_873 W.toSubring) (β : AuxStruct121 K L m → L)
    (hβ : ∀ c, β c ∈ aux_sym_2147 W.toSubring φ) (sum : ∑ c ∈ cs, β c * c.val c.h = 1) {y : V.auxDef_206}
    (hy : y ∈ aux_sym_2147 (⊤ : Subring (ResidueField W)) (V.aux_sym_27 φ)) : ∃ y' ∈ aux_sym_2147 W.toSubring φ, V.aux_sym_27 y' = y := by
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, tr⟩ := hb V
  have le : aux_sym_2147 W.toSubring φ ≤ V.V.toSubring := aux_lem_18066 (fun a ha => (V.above a).2 ha) hV.1
  set A := (ringHomSubringDef_10 V le).range
  have aux_sym_7235 : ∀ a, a ∈ A ↔ ∃ y' ∈ aux_sym_2147 W.toSubring φ, V.aux_sym_27 y' = a := fun a =>
    ⟨fun ⟨b, e⟩ => ⟨b, b.2, by rw [← e, eq_of_subring_lem_2]⟩, fun ⟨b, m, e⟩ => ⟨⟨b, m⟩, by rw [← e, eq_of_subring_lem_2]⟩⟩
  have aux_sym_4330 : ∀ {a}, a ∈ aux_sym_2147 W.toSubring φ → V.aux_sym_27 a ∈ A := fun m => (aux_sym_7235 _).2 ⟨_, m, rfl⟩
  have aux_sym_519 : ∀ a ∈ W.toSubring, algebraMap K L a ∈ aux_sym_2147 W.toSubring φ := fun a m => of_subring_lem_8 (alg_hom_mem_of_subring_lem m)
  have h_step_23937 : φ ∈ aux_sym_2147 W.toSubring φ := of_subring_lem_8 (aux_sym_6336 rfl)
  have aux_sym_10311 : ∀ a, algebraMap (ResidueField W) V.auxDef_206 a ∈ A := fun a => by
    obtain ⟨a, rfl⟩ := residue_surjective a
    exact V.aux_sym_4371 a ▸ aux_sym_4330 (aux_sym_519 a a.2)
  obtain ⟨y, hyV, rfl⟩ := V.aux_eq_lem_833 y
  obtain ⟨s, hs, s1, hsy⟩ := (h.closure K L W hW φ (tr φ hV).1).2.2.2.2.2.2.2.1 V hV y hyV
  have s0 := V.aux_iff_lem_786.2 s1
  rw [← aux_sym_7235]
  by_contra n
  let I : Ideal A :=
    { carrier := {a | a.1 * V.aux_sym_27 y ∈ A}
      add_mem' := fun a b => by simpa [add_mul] using add_mem a b
      zero_mem' := by simp
      smul_mem' := fun a b e => by simpa [mul_assoc] using mul_mem a.2 e }
  obtain ⟨P, hP, hI⟩ := aux_lem_24376 A aux_sym_10311 I (fun e => by
    have : (⟨_, aux_sym_4330 hs⟩ : A) ∈ I := show V.aux_sym_27 s * V.aux_sym_27 y ∈ A from V.aux_sym_6601 (le hs) hyV ▸ aux_sym_4330 hsy
    rw [e] at this
    exact s0 (congrArg Subtype.val this)) fun e => n (by
      have : (1 : A).1 * V.aux_sym_27 y ∈ A := (Ideal.eq_top_iff_one _).1 e
      simpa using this)
  obtain ⟨aux_sym_1303, hU⟩ := hb' ⟨V, P⟩
  set U := AuxNs364.ring ⟨V, P⟩
  have h_step_731 : aux_sym_2147 W.toSubring φ ≤ U.toSubring := fun a m => (hU a).2.1.2 ⟨le m, hP _ (aux_sym_4330 m)⟩
  have lt : ∀ a ∈ U, ∀ b, U.valuation b < 1 → U.valuation (a * b) < 1 := fun a m b l => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff a).2 m)).trans_lt l
  have one : ∀ a ∈ aux_sym_2147 W.toSubring φ, ¬ U.valuation a < 1 → P.1 (V.aux_sym_27 a) = 1 := fun a m l =>
    (hP _ (aux_sym_4330 m)).eq_of_not_lt fun e => l ((hU a).2.2.2 ⟨le m, e⟩)
  obtain ⟨c, m, hh⟩ : ∃ c ∈ cs, ¬ U.valuation (c.val c.h) < 1 := by
    by_contra! e
    have := U.valuation.map_sum_lt one_ne_zero fun c m => lt _ (h_step_731 (hβ c)) _ (e c m)
    simp [sum] at this
  obtain ⟨rfl, g, aux_sym_3952, lc, a, ha, b, hb, aux_sym_10448⟩ := hc c m
  have hB : c.val c.h ∈ aux_sym_2147 W.toSubring c.φ := aux_mem_lem_1421 aux_sym_519 h_step_23937 aux_sym_3952 fun i j => (g.coeff i j).2
  have h_step_24890 : c.ring W.toSubring ≤ U.toSubring := aux_lem_21301 (fun a m => h_step_731 (aux_sym_519 a m)) (h_step_731 h_step_23937) (h_step_731 aux_sym_3952)
    (aux_mem_lem_2751 U ((aux_iff_lem_231 U (h_step_731 hB)).2 hh))
  obtain ⟨G, hG⟩ := aux_lem_27337 c.G fun i j => (g.coeff i j).1
  have aux_sym_9299 := fun p => (aux_lem_14690 V (le h_step_23937) (le aux_sym_3952) p).2
  have aux_sym_7015 : ∀ p : W[X][Y], c.val (p.map (mapRingHom W.subtype)) ∈ aux_sym_2147 W.toSubring c.φ := fun p =>
    aux_mem_lem_1421 aux_sym_519 h_step_23937 aux_sym_3952 fun i j => by simp
  have t' := (mv _).1 hV
  have : V.aux_sym_27 (s * y) / V.aux_sym_27 s ∈ aux_decl_951 A P := by
    refine aux_lem_28003 P A hP aux_sym_10311 (aux_sym_4330 h_step_23937) (aux_sym_4330 aux_sym_3952) t' (G := G.map (mapRingHom (residue W))) ?_ ?_ ?_ (aux_sym_4330 hsy) (aux_sym_4330 hs) ?_
    · rw [← aux_sym_9299, hG]; exact (congrArg V.aux_sym_27 g.root).trans V.aux_sym_2057
    · rw [eq_of_poly_lem_261, eq_of_poly_ring_hom_lem_40, derivative_map, ← aux_sym_9299, ← aux_sym_9299]
      rw [← hG, eq_of_poly_lem_261, eq_of_poly_ring_hom_lem_40, derivative_map] at aux_sym_10448
      by_contra! e
      have := U.valuation.map_add_lt (lt a (h_step_24890 ha) _ (not_not.1 (mt (one _ (aux_sym_7015 _)) e.1)))
        (lt b (h_step_24890 hb) _ (not_not.1 (mt (one _ (aux_sym_7015 _)) e.2)))
      simp [aux_sym_10448] at this
    · intro a₀ m₀
      obtain ⟨a, m, rfl⟩ := (aux_sym_7235 a₀).1 m₀
      obtain ⟨n, p, hp, e⟩ := poly_coeff_eq_lem_21 h.aux_sym_452 g (lc m)
      obtain ⟨p, rfl⟩ := aux_lem_27337 p hp
      refine ⟨_, pow_mem (aux_sym_4330 hB) n, by rw [map_pow, one _ hB hh, one_pow], _, Eq.trans ?_ (aux_sym_9299 p)⟩
      rw [← V.aux_eq_lem_5221 (le hB), ← V.aux_sym_6601 (pow_mem (le hB) n) (le m), ← e]; rfl
    · rw [V.aux_sym_6601 (le hs) hyV, mul_div_cancel_left₀ _ s0]
      exact ((h.closure _ _ ⊤ (fun _ => trivial) _ t').2.2.2.1 _).1 hy P (hP _ (aux_sym_4330 h_step_23937))
  rw [V.aux_sym_6601 (le hs) hyV, mul_div_cancel_left₀ _ s0] at this
  obtain ⟨t, ht, e, m⟩ := this
  exact (hI ⟨t, ht⟩ m).ne e

end aux_sym_5167.AuxNs99.AuxNs3036
