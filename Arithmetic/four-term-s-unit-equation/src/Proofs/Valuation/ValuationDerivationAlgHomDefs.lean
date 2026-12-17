import Proofs.Valuation.ValuationDerivationFinset2

noncomputable section
namespace aux_sym_5167.AuxNs1603
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : AuxNs2334 D B T} {m : Fin 4} {t : Γ}
local notation "ι" => algebraMap K F
variable (C E u θ η t) in
structure aux_sym_8455 : Prop extends AuxStruct65 u C where
  dt : AuxStruct54 E u θ η
  sc : ∃ c : K, c ≠ 0 ∧ E = c • D
  aux_sym_4989 : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e
  bs : ∀ m, u m ∈ B ∧ aux_sym_10006 E (aux_sym_130 m u) ∈ B
  aux_sym_1771 : ∀ i, (∃ c, θ i = ι c) ∧ ∃ c, η i = ι c
  tm : ∀ e m, ∀ x ∈ aux_sym_4070 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (aux_decl_102 C e), ∀ y ∈ aux_sym_4070 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (aux_decl_102 C e), x / y ∈ aux_sym_2464 C e
  two : ∀ x, (C.S x).aux_sym_6643 2 = t
  aux_sym_3782 : ∀ x i j, i ≠ j → (C.S x).aux_sym_6643 (θ i - θ j) = 1
  pp : ∀ x i j, (C.S x).aux_sym_6643 (u i) = aux_sym_4 (C.S x).aux_sym_6643 u → (C.S x).aux_sym_6643 (u j) = aux_sym_4 (C.S x).aux_sym_6643 u →
    (C.S x).aux_sym_6643 (aux_sym_6886 E u θ i j) ≤ (C.S x).aux_sym_6643 2
  hs : ∀ x i j, ∃ (s : F) (k : K), ∀ d, s * s = θ i - θ j ∧ 2 * s * (C.S x).δ d s = η i - η j + 2 * ι k ∧
    ι k ∈ (C.S x).aux_sym_6643.valuationSubring
  hH : ∀ x, aux_sym_3254 u (C.S x).aux_sym_6643 → ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
    (C.S x).aux_sym_6643 (aux_sym_198 E ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < 1
variable (C E u θ η m) in
structure aux_sym_9950 (e : aux_sym_10287 C) (v : Valuation F Γ) (z : F) (n : ℕ) : Prop where
  pl : aux_sym_9762 K v
  ht : aux_sym_9748 (v z) = 1
  reg : aux_sym_8954 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (aux_decl_102 C e) v.valuationSubring
  hd : ∀ g, v (aux_decl_102 C e g) ≤ v g
  hm : aux_sym_9748 (v (aux_sym_157 (aux_sym_130 m u) 0)) = n
  or : n = 0 ∨ 7 ≤ n
  tm : ∀ g ∈ aux_sym_2464 C e, aux_sym_9748 (W C e g) = aux_sym_9748 (v g) ∧ (W C e g ≤ 1 → v g ≤ 1)
  ok : AuxNs149 u m v
  ord : aux_sym_61 v u m = n
namespace aux_sym_8455
variable (h : aux_sym_8455 E u θ η C t)
include h
theorem aux_sym_2179 (e : aux_sym_10287 C) (m : Fin 4) {x : F} (hx : x ∈ aux_sym_4070 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (aux_decl_102 C e)) : x ∈ aux_sym_2464 C e := by
  simpa using h.tm e m x hx 1 (by simp [aux_sym_4070])
theorem aux_sym_135 {σ : Type} [SetLike σ F] {O : σ} (a : ∀ c, ι c ∈ O) (m i : Fin 4) : aux_sym_130 m θ i ∈ O ∧ aux_sym_130 m η i ∈ O := by
  obtain ⟨⟨c, e⟩, c', e'⟩ := h.aux_sym_1771 (aux_sym_130 m id i)
  rw [aux_sym_9750 θ, aux_sym_9750 η, e, e']
  exact ⟨a c, a c'⟩
theorem aux_sym_7311 {e : aux_sym_10287 C} (a : AuxNs149 u m (W C e)) {v : Valuation F Γ} (b : valuationDef_6 (C.S e.1) (C.q e.1 e.2) (aux_sym_2464 C e) e.2 v) :
    ∃ z n, aux_sym_9950 E u θ η C m e v z n := by
  obtain ⟨aux_sym_8407, ⟨z, aux_sym_6691⟩, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩ := b
  have ok : AuxNs149 u m v := fun i hi => aux_eq_lem_427 h.ne (fun i j => (aux_sym_7089 _ (h.aux_sym_638 e i j)).2) (a i hi)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((aux_iff_lem_1548 aux_sym_8407).1 (ok.aux_sym_6713 h.ne).1)
  have o : aux_sym_61 v u m = n := by
    rw [← hn, aux_sym_6426.aux_sym_61, ← ok _ (aux_ne_lem_48 (i := 3) (by decide)), ← aux_eq_lem_12649 (h.ne _) (h.ne _), ok.aux_sym_157, aux_eq_lem_4693, map_div₀,
      ok _ (aux_ne_lem_48 (i := 3) (by decide))]
  obtain ⟨c, -, hc⟩ := h.sc
  refine ⟨z, n, aux_sym_8407, aux_sym_6691, ⟨h.dt.aux_sym_130 m, fun g hg => ?_, fun g hg => (aux_sym_9087 g).1.trans hg,
    fun i hi => ⟨(ok.aux_decl_137 h.ne hi).le, aux_lem_26548 (ok.aux_decl_137 h.ne hi)⟩, h.aux_sym_135 (aux_lem_19099 aux_sym_8407) m, by simpa using aux_mem_lem_1462 aux_sym_8407 7⟩,
    fun g => (aux_sym_9087 g).1, hn, ?_, aux_sym_7089, ok, o⟩
  · rw [hc]; exact aux_mem_lem_2383 aux_sym_8407 aux_sym_5404 c g hg
  · have := h.aux_sym_4989 v aux_sym_8407 ⟨z, aux_sym_6691⟩ m
    rw [o] at this
    omega
theorem fin {e : aux_sym_10287 C} (a : AuxNs149 u m (W C e)) {f : F} (hf : f ∈ aux_sym_2464 C e)
    (hR : ∀ R : Subalgebra K F, aux_sym_8954 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (aux_decl_102 C e) R → aux_sym_157 (aux_sym_130 m u) 0 ∈ R ∧ (aux_sym_157 (aux_sym_130 m u) 0)⁻¹ ∈ R → (aux_sym_10006 E (aux_sym_130 m u))⁻¹ ∈ R → f ∈ R)
    (aux_sym_6589 : ∀ v z n, aux_sym_9950 E u θ η C m e v z n → v f ≤ 1) : (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (W C e f) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, b⟩
  · have g : ∀ i, aux_sym_157 (aux_sym_130 m u) i ∈ R ∧ (aux_sym_157 (aux_sym_130 m u) i)⁻¹ ∈ R := fun i => by
      rw [aux_sym_157, inv_div, div_neg, div_eq_mul_inv, div_eq_mul_inv, aux_sym_9750 u m i, aux_sym_9750 u m 3]
      exact ⟨mul_mem (neg_mem (r1 _ (h.bs _).1).1) (r1 _ (h.bs _).1).2,
        neg_mem (mul_mem (r1 _ (h.bs _).1).1 (r1 _ (h.bs _).1).2)⟩
    obtain ⟨c, -, hc⟩ := h.sc
    refine (r2 f (hR R ⟨h.dt.aux_sym_130 m, fun g hg => ?_, fun g hg => (r2 g hg).2.1, fun i _ => g i,
      h.aux_sym_135 R.algebraMap_mem m, ?_⟩ (g 0) (r1 _ (h.bs m).2).2)).2.2.2
    · rw [hc, Derivation.smul_apply]; exact R.smul_mem (r2 g hg).1 c
    · have := R.algebraMap_mem (7 : K)⁻¹
      rwa [map_inv₀, map_ofNat] at this
  · obtain ⟨z, n, c⟩ := h.aux_sym_7311 a b
    rw [(c.tm f hf).1]; exact (aux_iff_lem_1548 c.pl).1 (aux_sym_6589 v z n c)
theorem aux_sym_5862 (x : C.V) (n : ℕ) : (C.S x).aux_sym_6643 (2 ^ n) = t ^ n := by rw [map_pow, h.two]
theorem tod (n : ℕ) : aux_sym_9748 (t ^ n) = 0 := by rw [← h.aux_sym_5862 C.root, (C.S _).aux_sym_4058]
theorem aux_decl_162 : t < 1 := (h.two C.root).symm.trans_lt AuxNs1900.aux_sym_7395
theorem aux_sym_8248 (e : aux_sym_10287 C) : W C e 2 = t := by
  have := alg_hom_eq_lem_27 _ e.2 2
  rwa [map_ofNat, h.two] at this
theorem aux_sym_8905 {x : C.V} (a : AuxNs149 u m (C.S x).aux_sym_6643) {i : Fin 4} (hi : i ≠ 0) : (C.S x).aux_sym_6643 (aux_sym_6886 E (aux_sym_130 m u) (aux_sym_130 m θ) i 3) ≤ (C.S x).aux_sym_6643 2 := by
  rw [aux_eq_lem_12315]; exact h.pp x _ _ (a _ (aux_ne_lem_48 hi)) (a _ (aux_ne_lem_48 (by decide)))
theorem aux_lem_8047 {x : C.V} (a : AuxNs149 u m (C.S x).aux_sym_6643) {y : F} (e : (C.S x).aux_sym_6643 (aux_sym_157 (aux_sym_130 m u) 0) = (C.S x).aux_sym_6643 (y ^ 28))
    (b : (C.S x).aux_sym_6643 (y ^ 4 * aux_decl_181 E (aux_sym_130 m u)) ≤ (C.S x).aux_sym_6643 2) : aux_sym_3628 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (C.S x).aux_sym_6643 y :=
  ⟨h.dt.aux_sym_130 m, AuxNs1900.aux_sym_7395, (pow_le_one_iff_of_nonneg (a := (C.S x).aux_sym_6643 y) zero_le' (by norm_num : 28 ≠ 0)).1
    (((map_pow _ _ _).symm.trans e.symm).trans_le (a.aux_sym_6713 h.ne).1), e, a.aux_decl_137 h.ne (by decide), a.aux_decl_137 h.ne (by decide),
    fun i j c => by rw [aux_sym_9750 θ m i, aux_sym_9750 θ m j]; exact h.aux_sym_3782 x _ _ (aux_ne_lem_244 m i j c), h.aux_sym_8905 a (by decide),
    h.aux_sym_8905 a (by decide), b⟩
theorem aux_sym_653 {x : C.V} (a : aux_sym_3254 u (C.S x).aux_sym_6643) (m : Fin 4) : aux_sym_3628 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (C.S x).aux_sym_6643 1 :=
  h.aux_lem_8047 (a.aux_decl_7 m) (by rw [a.aux_sym_6713 h.ne, one_pow, map_one]) (by
    have b : (C.S x).aux_sym_6643 (aux_sym_6886 E (aux_sym_130 m u) (aux_sym_130 m θ) 0 3) ≤ (C.S x).aux_sym_6643 2 := by rw [aux_eq_lem_12315]; exact h.pp x _ _ (a _) (a _)
    exact (congrArg (C.S x).aux_sym_6643 (by linear_combination -(h.dt.aux_sym_130 m).aux_sym_1061)).trans_le ((C.S x).aux_sym_6643.map_add_le
      ((C.S x).aux_sym_6643.map_sub_le b (h.aux_sym_8905 (a.aux_decl_7 m) (i := 1) (by decide))) (h.aux_sym_8905 (a.aux_decl_7 m) (i := 2) (by decide))))
theorem aux_decl_238 (e : aux_sym_10287 C) {i j : Fin 4} (c : i ≠ j) (a : (C.S e.1).aux_sym_6643 (aux_sym_6886 E (aux_sym_130 m u) (aux_sym_130 m θ) i j) ≤ (C.S e.1).aux_sym_6643 2) :
    W C e (aux_sym_2701 E (aux_sym_130 m u) i j) = 1 := by
  have b := h.aux_sym_3782 e.1 _ _ (aux_ne_lem_244 m i j c)
  obtain ⟨⟨c1, e1⟩, -⟩ := h.aux_sym_1771 (aux_sym_130 m id i)
  obtain ⟨⟨c2, e2⟩, -⟩ := h.aux_sym_1771 (aux_sym_130 m id j)
  rw [aux_sym_6886, aux_sym_9750 θ m i, aux_sym_9750 θ m j] at a
  rw [e1, e2, ← map_sub] at a b
  exact (aux_sym_3679 _ e.2 ((a.trans_lt AuxNs1900.aux_sym_7395).trans_eq b.symm)).trans ((alg_hom_eq_lem_27 _ _ _).trans b)
variable [CharZero F]
theorem aux_decl_148 : 0 < t := (aux_lt_lem_1207 (C.S C.root).aux_sym_6643 two_ne_zero).trans_eq (h.two _)
theorem aux_sym_283 [IsAlgClosed K] {x : C.V} (a : AuxNs149 u m (C.S x).aux_sym_6643) : ∃ y, aux_sym_3628 E (aux_sym_130 m u) (aux_sym_130 m θ) (aux_sym_130 m η) (C.S x).aux_sym_6643 y := by
  rcases AuxStruct65.aux_sym_988 a with b | b
  · exact ⟨1, h.aux_sym_653 b m⟩
  obtain ⟨d⟩ := h.toAuxStruct65.aux_decl_308 x
  have k := aux_sym_7842 _ d (h.tod 7) ((h.toAuxStruct65.aux_lem_9108 m).le (fun _ => aux_sym_157 (aux_sym_130 m u) 0 * aux_decl_181 E (aux_sym_130 m u) ^ 7) (pow_pos h.aux_decl_148 7).ne' (h.tod 7)
    (fun e => h.aux_sym_2179 e m (by simp [aux_sym_4070])) (fun _ _ _ _ _ => aux_sym_1626) (fun e c _ => by
      have c' := h.toAuxStruct65.aux_decl_215 c
      rw [map_mul, c'.aux_sym_6713 h.ne, one_mul, map_pow, ← h.two e.1]
      exact pow_le_pow_left' (by simpa using (h.aux_sym_653 c' m).aux_sym_6909) 7)
    (fun e c => h.fin (h.aux_sym_6833 e m c) (h.aux_sym_2179 e m (by simp [aux_sym_4070])) (fun R r g _ => (r.aux_decl_202 g).1) fun v z n c => by
      have := aux_le_lem_714 c.pl c.ht c.reg.aux_sym_6275 (c.reg.toAuxStruct54.aux_sym_6713 0) c.hm (one_mem _)
        (sub_mem (c.reg.all 2 (by decide)).1 (c.reg.all 1 (by decide)).1) c.or
      rw [c.reg.toAuxStruct54.aux_sym_3928] at this
      exact (congrArg v (by rw [aux_decl_181]; ring)).trans_le this) ⟨x, d⟩ (b.aux_sym_9054 d))
  obtain ⟨c, hc⟩ := (C.S x).scale (aux_sym_157 (aux_sym_130 m u) 0)
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 28)
  rw [map_pow] at hc
  refine ⟨_, h.aux_lem_8047 a hc (le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) zero_le' ?_)⟩
  rw [map_mul, hc, ← map_mul] at k
  rw [h.two, ← map_pow]
  exact (congrArg (C.S x).aux_sym_6643 (by ring)).trans_le k
omit h in
theorem ne_zero_of_valuation_lem_9 {e : aux_sym_10287 C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : aux_sym_9950 E u θ η C m e v z n) (hu : ∀ i, u i ≠ 0) :
    v (aux_sym_2275 (aux_sym_130 m u) * aux_sym_1100 E (aux_sym_130 m u) (aux_sym_130 m θ) ^ 4) ≤ 1 ∧ (n ≠ 0 → v (aux_sym_2275 (aux_sym_130 m u) * aux_sym_1100 E (aux_sym_130 m u) (aux_sym_130 m θ) ^ 4) = 1 → n = 8) := by
  obtain ⟨b, aux_sym_8407, b', aux_sym_6691, e1⟩ := c.reg.aux_sym_364
  have := lead (X := aux_sym_1100 E (aux_sym_130 m u) (aux_sym_130 m θ)) c.pl c.ht c.reg.aux_sym_6275 (c.reg.toAuxStruct54.aux_sym_6713 0) c.hm (c.reg.all 1 (by decide)).1 aux_sym_8407 aux_sym_6691
    (by rwa [c.reg.toAuxStruct54.aux_sym_3928]) c.or
  rw [map_mul, aux_sym_2275, map_div₀, map_mul, map_pow, c.ok.aux_decl_137 hu (i := 1) (by decide), c.ok.aux_decl_137 hu (i := 2) (by decide), mul_one,
    one_pow, div_one, ← map_mul]
  exact ⟨this.1, this.2.1⟩
theorem mem_of_valuation_lem_2 {e : aux_sym_10287 C} {v : Valuation F Γ} {z : F} {n : ℕ} (c : aux_sym_9950 E u θ η C m e v z n) (a : aux_sym_3254 u (W C e)) :
    aux_sym_157 (aux_sym_130 m u) 0 ∈ v.valuationSubring ∧ (aux_sym_157 (aux_sym_130 m u) 0)⁻¹ ∈ v.valuationSubring :=
  have b := aux_sym_3254.aux_sym_6713 (w := v) (fun i => aux_eq_lem_427 h.ne (fun i j => (c.tm _ (h.aux_sym_638 e i j)).2) (a i)) h.ne m
  ⟨b.le, aux_lem_26548 b⟩
theorem aux_sym_8847 : ((∀ e m, aux_sym_10453 u m (W C e) → W C e (aux_sym_2275 (aux_sym_130 m u) * aux_sym_1100 E (aux_sym_130 m u) (aux_sym_130 m θ) ^ 4) ≤ t ^ 12) ∧
    ∀ x m, AuxNs149 u m (C.S x).aux_sym_6643 → (C.S x).aux_sym_6643 (aux_sym_2275 (aux_sym_130 m u) * aux_sym_1100 E (aux_sym_130 m u) (aux_sym_130 m θ) ^ 4) ≤ t ^ 12) ∨
    ∀ e m, aux_sym_10453 u m (W C e) → ∀ v z n, aux_sym_9950 E u θ η C m e v z n → n = 0 ∨ n = 8 := by
  refine (h.toAuxStruct65.aux_sym_2433 (fun m => aux_sym_2275 (aux_sym_130 m u) * aux_sym_1100 E (aux_sym_130 m u) (aux_sym_130 m θ) ^ 4) (aux_sym_2275 (aux_sym_130 0 u) * aux_sym_1443 E (aux_sym_130 0 u) ^ 4) (pow_pos h.aux_decl_148 12).ne' (h.tod 12)
    (fun e m => ⟨h.aux_sym_2179 e m (by simp [aux_sym_4070]), h.aux_sym_2179 e 0 (by simp [aux_sym_4070])⟩) (fun x m a b => ?_)
    (fun e m c => h.fin (h.aux_sym_6833 e m c) (h.aux_sym_2179 e m (by simp [aux_sym_4070])) (fun R r g _ => (r.aux_decl_202 g).2.2.1)
      fun v z n c => (ne_zero_of_valuation_lem_9 c h.ne).1)
    fun e c => h.fin (c.aux_decl_7 0) (h.aux_sym_2179 e 0 (by simp [aux_sym_4070])) (fun R r g _ => (r.aux_decl_202 g).2.1)
      fun v z n k => (k.reg.aux_decl_202 (h.mem_of_valuation_lem_2 k c)).2.1).imp_right fun a e m b v z n c => ?_
  · have p := h.aux_sym_653 a m
    obtain ⟨s, hs, aux_sym_4847⟩ := aux_lem_13051 p.aux_decl_421
    have := p.aux_sym_6329; have := aux_lem_26548 p.g2
    have : aux_sym_2701 E (aux_sym_130 m u) 1 3 ∈ (C.S x).aux_sym_6643.valuationSubring := p.aux_decl_362.le
    have : aux_sym_157 (aux_sym_130 m u) 0 ∈ (C.S x).aux_sym_6643.valuationSubring := (a.aux_sym_6713 h.ne m).le
    have : aux_sym_157 (aux_sym_130 m u) 1 ∈ (C.S x).aux_sym_6643.valuationSubring := p.g1.le
    rw [one_pow, one_mul] at aux_sym_4847
    have k : (C.S x).aux_sym_6643 (aux_sym_2275 (aux_sym_130 m u) * (aux_sym_1100 E (aux_sym_130 m u) (aux_sym_130 m θ) - aux_sym_1443 E (aux_sym_130 m u)) ^ 4) ≤ t ^ 12 := (aux_sym_8340
      (r := aux_sym_157 (aux_sym_130 m u) 0 * aux_sym_157 (aux_sym_130 m u) 1 * (aux_sym_157 (aux_sym_130 m u) 2)⁻¹ ^ 3 * (3 * 7⁻¹ * aux_sym_2701 E (aux_sym_130 m u) 1 3 * s ^ 2) ^ 4) (by vr)
      (by rw [aux_sym_1100, aux_sym_4847, aux_sym_2275]; ring)).trans_eq (h.aux_sym_5862 x 12)
    rw [h.dt.aux_eq_lem_3051 0, ← h.dt.aux_eq_lem_3051 m] at b ⊢
    refine lt_of_valuation_lem_139 _ (k.trans_lt (b.elim (fun c => c.trans_eq ((C.S x).aux_sym_6643.map_eq_of_sub_lt (lt_of_valuation_lem_139 _ ?_)).symm) id))
    exact ((congrArg (C.S x).aux_sym_6643 (by ring)).trans_le k).trans_lt c
  · exact (Classical.em _).imp_right fun n0 => (ne_zero_of_valuation_lem_9 c h.ne).2 n0
      (aux_eq_lem_13886 c.pl (a e m b).1 ((c.tm _ (h.aux_sym_2179 e m (by simp [aux_sym_4070]))).1.symm.trans (a e m b).2))
end aux_sym_8455

end aux_sym_5167.AuxNs1603
