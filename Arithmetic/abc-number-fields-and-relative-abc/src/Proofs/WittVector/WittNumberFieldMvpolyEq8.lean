import Proofs.WittVector.WittMvpolyRingHom48
import Proofs.General.AuxLeLemmas155
import Proofs.WittVector.WittMvpolyMatrix79
import Proofs.NumberField.NumberFieldPlaceMvpoly144

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)
open Fintype (card)
open AuxNs6505

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma aux_eq_lem_12201 (a b : aux_sym_87 fun _ : Fin 1 => m + 1) :
    aux_sym_377 p (1 : Fin 1 → ℝ) (a + b) = aux_sym_377 p (1 : Fin 1 → ℝ) a + aux_sym_377 p (1 : Fin 1 → ℝ) b := by
  unfold aux_sym_377
  exact map_add _ _ _

private lemma coeff_mem_of_submodule_lem_2 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (d : ℕ)
    (P : AuxStruct4 S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d) (k : ℕ) :
    ∀ J, (P ^ k).coeff J ∈ N (k * d : ℕ) := by
  classical
  induction k with
  | zero =>
    intro J
    rw [pow_zero, coeff_one]
    split_ifs
    · simpa using h1
    · exact Submodule.zero_mem _
  | succ k ih =>
    intro J
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q _ => ?_
    exact hN (le_of_eq (by push_cast; ring)) (hmul _ _ _ _ (hP q.1) (ih q.2))

omit [Fact p.Prime] in
private lemma coeff_lem_87 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (𝔅 : Submodule K S) (d : ℕ)
    (P : AuxStruct4 S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d)
    (hB : ∀ J, aux_sym_377 p (1 : Fin 1 → ℝ) J ≤ 1 → P.coeff J ∈ 𝔅) (c : ℕ) :
    ∀ J, aux_sym_377 p (1 : Fin 1 → ℝ) J ≤ (c + 1 : ℕ) →
        (P ^ (c + 1)).coeff J ∈ 𝔅 * N ((c + 1) * d : ℕ) := by
  classical
  have hNN : ∀ a b, N a * N b ≤ N (a + b) := fun a b =>
    Submodule.mul_le.mpr fun y hy z hz => hmul _ _ _ _ hy hz
  induction c with
  | zero =>
    intro J aux_sym_5952
    rw [zero_add, pow_one]
    have hb := hB J (by simpa using aux_sym_5952)
    have h_step_48525 : (1 : S) ∈ N ((0 + 1) * d : ℕ) := hN (by positivity) h1
    simpa using Submodule.mul_mem_mul hb h_step_48525
  | succ c ih =>
    intro J aux_sym_5952
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have aux_sym_1264 : aux_sym_377 p (1 : Fin 1 → ℝ) J = aux_sym_377 p 1 q.1 + aux_sym_377 p 1 q.2 := by
      rw [← hq]; exact aux_eq_lem_12201 _ _
    by_cases h_step_45880 : aux_sym_377 p (1 : Fin 1 → ℝ) q.1 ≤ 1
    · have hm := Submodule.mul_mem_mul (hB _ h_step_45880)
        (coeff_mem_of_submodule_lem_2 N hN h1 hmul d P hP (c + 1) q.2)
      refine mul_le_mul' le_rfl (hN ?_) hm
      push_cast; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · have h2 : aux_sym_377 p (1 : Fin 1 → ℝ) q.2 ≤ (c + 1 : ℕ) := by
        push_cast at aux_sym_5952 ⊢; linarith
      have hm := Submodule.mul_mem_mul (ih q.2 h2) (hP q.1)
      rw [mul_assoc] at hm
      rw [mul_comm (P.coeff q.1)]
      have hle : N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ) ≤ N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        (hNN _ _).trans (hN (le_of_eq (by push_cast; ring)))
      have hle' : 𝔅 * (N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ)) ≤ 𝔅 * N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        mul_le_mul' le_rfl hle
      exact hle' hm

private lemma aux_le_lem_8594 (aux_sym_8186 : auxDef_8382) (m d e : ℕ)
    (he : e ≤ aux_sym_217 (m + 2) 1 (4 * (m + 1) * d)) :
    e + 4 * (m + 1) * d + 1 ≤ aux_sym_217 (m + 2) 2 d := by
  obtain ⟨hF, -, hG⟩ := aux_sym_8186 (m + 2)
  obtain ⟨aux_sym_6565, -, hsum, -⟩ := hG _ hF
  unfold aux_sym_217 at he ⊢
  rw [pow_one] at he
  rw [show (9 : ℕ) ^ 2 = 81 by norm_num]
  set F := aux_sym_6031 (m + 2)
  set k := 4 * (m + 1) * d
  have h1 : k ≤ F^[9] k := aux_sym_6565 0 9 k k (by norm_num) le_rfl
  have h2 := (hsum 9 k e k he h1).1
  have h3 : k ≤ F^[1] d := by
    change k ≤ aux_sym_6031 (m + 2) d
    unfold aux_sym_6031
    have hsq : 4 * (m + 1) * d ≤ (m + 2 + d + 2) ^ 2 := by
      zify; nlinarith [sq_nonneg ((m : ℤ) + 1 - d)]
    refine hsq.trans (Nat.pow_le_pow_right (by omega) ?_)
    nlinarith
  have h4 : F^[9 + 1] k ≤ F^[10] (F^[1] d) := aux_sym_6565 _ 10 _ _ (by norm_num) h3
  rw [← Function.iterate_add_apply] at h4
  have h5 : F^[10 + 1] d ≤ F^[81] d := aux_sym_6565 _ 81 d d (by norm_num) le_rfl
  have aux_sym_10106 : e + k + 1 ≤ 1000 * (e + k + e * k + 1) := by nlinarith
  calc e + k + 1 ≤ 1000 * (e + k + e * k + 1) := aux_sym_10106
    _ ≤ F^[9 + 1] k := h2
    _ ≤ F^[10 + 1] d := h4
    _ ≤ F^[81] d := h5

private lemma mem_of_submodule_lem_93 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) {y : S} {a : ℝ} (hy : y ∈ N a) :
    ∀ n : ℕ, y ^ n ∈ N (n * a) := by
  intro n
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih hy
    convert this using 2
    push_cast
    ring

private lemma mem_of_submodule_lem_50 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b))
    (𝔅 : Submodule K S) {u v : ℝ} {a X : S} (ha : a ∈ N u) (hX : X ∈ 𝔅 * N v) :
    a * X ∈ 𝔅 * N (v + u) := by
  rw [mul_comm a X]
  have h1 : X * a ∈ 𝔅 * N v * N u := Submodule.mul_mem_mul hX ha
  rw [mul_assoc] at h1
  have hle : N v * N u ≤ N (v + u) := Submodule.mul_le.2 fun y hy z hz => hmul _ _ _ _ hy hz
  have hle' : 𝔅 * (N v * N u) ≤ 𝔅 * N (v + u) :=
    Submodule.mul_le.2 fun b hb w hw => Submodule.mul_mem_mul hb (hle hw)
  exact hle' h1

theorem aux_sym_8346 : AuxNs6505 := by
  intro span aux_sym_8186 elim m d
  obtain ⟨e, he, H⟩ := elim (m + 2) 1 (m + 1) (4 * (m + 1) * d) (by omega) (by omega)
  have hG := aux_le_lem_8594 aux_sym_8186 m d e he
  refine ⟨e, by dsimp only; omega, ?_⟩
  intro p _ hp K S ι _ _ _ _ _ _ _ Q x 𝔅 l t hQ aux_sym_8921 aux_sym_8976
  dsimp only at hp ⊢
  classical
  obtain ⟨b₀, hb₀, hmax⟩ := Q.support.exists_max_image
    (fun b => Finsupp.weight (aux_sym_3754 (p := p) l) b)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ))
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  obtain ⟨α, h_step_15877⟩ : ∃ α, α = auxDef_1233 l b₀ := ⟨_, rfl⟩
  have h_step_428 : Finsupp.weight (aux_sym_3754 (p := p) l) α =
      Finsupp.weight (aux_sym_3754 (p := p) l) b₀ := by
    have h := finsupp_eq_lem_90 l b₀
    rw [← h_step_15877] at h
    conv_rhs => rw [← h]
    suffices h0 : Finsupp.weight (aux_sym_3754 (p := p) l)
        (Finsupp.mapDomain (aux_sym_6013 l) (aux_decl_284 l b₀)) = 0 by
      rw [map_add, h0, zero_add]
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
      (fun _ _ _ => by rw [add_smul])]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [aux_sym_3754, aux_sym_6013]
  have hα : ∀ b ∈ Q.support, Finsupp.weight (aux_sym_3754 (p := p) l) b ≤
      Finsupp.weight (aux_sym_3754 (p := p) l) α := fun b hb => h_step_428 ▸ hmax b hb
  have h_step_13320 : ∀ v : aux_sym_384 (fun _ : ι => m + 1), v.1.1 = l → α v = 0 := by
    intro v aux_sym_6589
    simp [h_step_15877, auxDef_1233, aux_sym_6589]
  obtain ⟨f, h_step_21895⟩ : ∃ f, f = coeffSumDef_8 l α Q := ⟨_, rfl⟩
  have hf : f ≠ 0 := by rw [h_step_21895, h_step_15877]; exact aux_ne_zero_lem_473 l Q hb₀
  have h_step_36828 : ∀ a ∈ f.support, aux_sym_8248 p a 0 ≤ d * p ^ m := h_step_21895 ▸ aux_le_lem_8921 l α Q aux_sym_8921
  have h_step_30869 : ∀ a ∈ f.support, aux_sym_377 p (1 : Fin 1 → ℝ) a ≤ d := by
    intro a ha
    rw [AuxNs4217.sum_eq_lem_677, Fin.sum_univ_one, div_le_iff₀ aux_sym_6094]
    exact_mod_cast h_step_36828 a ha
  have h_step_35926 : ∀ n : ℕ, f ^ n ∈ submoduleDef_45 p (fun _ : Fin 1 => m + 1) K 1 (n * d : ℕ) := by
    intro n
    induction n with
    | zero =>
      refine aux_sym_6919.2 fun a ha => ?_
      rw [pow_zero, support_one, Finset.mem_singleton] at ha
      subst ha
      simp [aux_sym_377]
    | succ n ih =>
      rw [pow_succ]
      have := aux_sym_3570 ih (aux_sym_6919.2 h_step_30869)
      convert this using 2
      push_cast
      ring
  have hep : e < p := by omega
  obtain ⟨M, J, A, h, aux_sym_8602, h_step_43335, h_step_36098, h_step_46070⟩ := H p hep K (f ^ (4 * (m + 1))) (pow_ne_zero _ hf)
    (by simpa [mul_assoc] using h_step_35926 (4 * (m + 1)))
  obtain ⟨y, h_step_11123⟩ : ∃ y : aux_sym_3628 p (Fin 1) S, y = fun _ => x l := ⟨_, rfl⟩
  obtain ⟨z, h_step_4499⟩ : ∃ z : S, z = (x l).coeff 0 ^ p ^ m := ⟨_, rfl⟩
  obtain ⟨h_step_38577, h_step_40752, h_step_46457, h_step_24932, -, -, -, h_step_9133⟩ := span p K (m + 1) (Fin 1) S y
  obtain ⟨-, -, -, h_step_20795, -, -, -, h_step_29618⟩ := span p K (m + 1) ι S x
  obtain ⟨aux_sym_5862, h_step_9282⟩ : ∃ aux_sym_5862 : Unit → WittVector p S,
      aux_sym_5862 = fun _ => WittVector.teichmuller p ((x l).coeff 0) := ⟨_, rfl⟩
  obtain ⟨h_step_20928, aux_sym_9572, h_step_55750, h_step_34611, -, -, -, -⟩ := span p K (m + 1) Unit S aux_sym_5862
  have hYX : ∀ k : ℝ, submoduleDef_114 p K (m + 1) y k ≤ submoduleDef_114 p K (m + 1) x k := by
    intro k
    have := h_step_29618 (Fin 1) y 1 k (fun _ => by simpa [h_step_11123] using h_step_20795 l)
    simpa using this
  have hTY : ∀ k : ℝ, submoduleDef_114 p K (m + 1) aux_sym_5862 k ≤ submoduleDef_114 p K (m + 1) y k := by
    intro k
    have := h_step_9133 Unit aux_sym_5862 1 k (fun _ j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [h_step_9282, WittVector.teichmuller_coeff_zero]
        simpa [h_step_11123] using h_step_24932 0 0 (Nat.succ_pos m)
      · simp only [h_step_9282, WittVector.teichmuller_coeff_pos _ _ _ hj0]
        exact Submodule.zero_mem _)
    simpa using this
  have h_step_36618 : ∀ k : ℕ, z ^ k ∈ submoduleDef_114 p K (m + 1) aux_sym_5862 k := by
    intro k
    have h0 := h_step_34611 () 0 (Nat.succ_pos m)
    have e0 : (aux_sym_5862 ()).coeff 0 = (x l).coeff 0 := by rw [h_step_9282, WittVector.teichmuller_coeff_zero]
    rw [e0] at h0
    have := mem_of_submodule_lem_93 _ aux_sym_9572 h_step_55750 h0 (p ^ m * k)
    rw [h_step_4499, ← pow_mul]
    convert this using 2
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
    push_cast
    field_simp
    ring
  obtain ⟨P, h_step_45036⟩ : ∃ P, P = shift p m y f := ⟨_, rfl⟩
  have hPc : ∀ I, P.coeff I = ev K _ y (D p K I f) :=
      fun I => h_step_45036 ▸ AuxNs4217.aux_lem_10760 y f I
  have hPN : ∀ I, P.coeff I ∈ submoduleDef_114 p K (m + 1) y (d : ℕ) := by
    intro I
    rw [hPc]
    refine Submodule.mem_map.2 ⟨D p K I f, aux_sym_6919.2 fun a ha => ?_, rfl⟩
    obtain ⟨b, hb, hbt⟩ := aux_eq_lem_3130 ha
    have h1 := h_step_36828 b hb
    have h2 : aux_sym_8248 p a 0 ≤ aux_sym_8248 p b 0 := by rw [hbt, Pi.add_apply]; exact Nat.le_add_right _ _
    rw [AuxNs4217.sum_eq_lem_677, Fin.sum_univ_one, div_le_iff₀ aux_sym_6094]
    exact_mod_cast h2.trans h1
  have h_step_55255 : ∀ I, aux_sym_377 p (1 : Fin 1 → ℝ) I ≤ 1 → P.coeff I ∈ 𝔅 := by
    intro I hI
    rw [hPc, h_step_11123, h_step_21895, finsupp_lem l x Q α hα h_step_13320 I, ← AuxNs4217.aux_lem_10760]
    refine aux_sym_8976 _ ?_
    have := card_finsupp_le_lem (p := p) l I b₀ (aux_sym_8921 b₀ hb₀)
    rw [← h_step_15877] at this
    push_cast at this ⊢
    linarith
  have aux_sym_5406 := coeff_lem_87 _ h_step_38577 h_step_40752 h_step_46457 𝔅 d P hPN h_step_55255 (4 * m + 3)
  have h4 : 4 * m + 3 + 1 = 4 * (m + 1) := by ring
  rw [h4] at aux_sym_5406
  have h_step_38812 : ev K (fun _ : Fin 1 => m + 1) y (aux_sym_2528 p _ K h) = aeval (fun _ : Fin 1 => z) h := by
    simp only [aux_sym_2528]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine congrArg (fun g => aeval g h) (funext fun i => ?_)
    rw [Nat.add_sub_cancel, map_pow, h_step_4499]
    congr 1
    have hu := AuxNs4217.coeff_lem_44 (p := p) (m := m) (S := K)
      (⟨(i, 0), Nat.succ_pos m⟩ : aux_sym_384 fun _ : Fin 1 => m + 1)
    simp only at hu
    rw [hu]
    simp only [ev, h_step_11123]
    exact aeval_X _ _
  have h_step_21811 : aeval (fun _ : Fin 1 => z) h ∈ 𝔅 * submoduleDef_114 p K (m + 1) y
      ((4 * (m + 1) * d : ℕ) + e) := by
    rw [← h_step_38812, h_step_36098, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_mul]
    have hA : ev K _ y (A i) ∈ submoduleDef_114 p K (m + 1) y e := Submodule.mem_map.2 ⟨A i, (h_step_46070 i).2, rfl⟩
    have hD : ev K _ y (D p K (J i) (f ^ (4 * (m + 1)))) = (P ^ (4 * (m + 1))).coeff (J i) := by
      rw [← AuxNs4217.aux_lem_10760, h_step_45036, h_step_21895, shift, shift, map_pow]
    rw [hD]
    have aux_sym_5952 := (h_step_46070 i).1
    have := mem_of_submodule_lem_50 _ h_step_46457 𝔅 hA (aux_sym_5406 (J i) (by push_cast at aux_sym_5952 ⊢; linarith))
    simpa [mul_assoc] using this
  obtain ⟨s₀, hs₀, aux_sym_2099⟩ := h.support.exists_min_image (fun s => s 0)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp aux_sym_8602))
  have hc₀ : h.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀
  have hsum : ∀ s : Fin 1 →₀ ℕ, (s.sum fun _ n => n) = s 0 := by
    intro s
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one]
  have hle : ∀ s ∈ h.support, s 0 ≤ e := by
    intro s hs
    have := le_totalDegree hs
    rw [hsum] at this
    omega
  have aux_sym_8200 : ∀ s : Fin 1 →₀ ℕ, (s.prod fun _ k => z ^ k) = z ^ s 0 := by
    intro s
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_one]
  have hgt : ∀ s ∈ h.support.erase s₀, s₀ 0 + 1 ≤ s 0 := by
    intro s hs
    obtain ⟨aux_sym_8036, hs⟩ := Finset.mem_erase.mp hs
    have h1 := aux_sym_2099 s hs
    have h2 : s 0 ≠ s₀ 0 := fun heq =>
      aux_sym_8036 (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact heq)
    omega
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : S,
      w₀ = ∑ s ∈ h.support.erase s₀, h.coeff s • z ^ (s 0 - s₀ 0 - 1) := ⟨_, rfl⟩
  have hH : aeval (fun _ : Fin 1 => z) h = h.coeff s₀ • z ^ s₀ 0 + z ^ (s₀ 0 + 1) * w₀ := by
    conv_lhs => rw [h.as_sum]
    rw [map_sum, ← Finset.add_sum_erase _ _ hs₀, hw₀, Finset.mul_sum]
    congr 1
    · rw [aeval_monomial, aux_sym_8200, Algebra.smul_def]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [aeval_monomial, aux_sym_8200, Algebra.smul_def, mul_left_comm, ← pow_add]
      have := hgt s hs
      rw [show s₀ 0 + 1 + (s 0 - s₀ 0 - 1) = s 0 by omega]
  have h_step_21449 : w₀ ∈ submoduleDef_114 p K (m + 1) aux_sym_5862 e := by
    rw [hw₀]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (h_step_20928 ?_ (h_step_36618 _))
    have h2 := hle s (Finset.mem_of_mem_erase hs)
    exact_mod_cast (by omega : s 0 - s₀ 0 - 1 ≤ e)
  have h_step_9834 : ∀ a b : ℝ, a ≤ b →
      𝔅 * submoduleDef_114 p K (m + 1) y a ≤ 𝔅 * submoduleDef_114 p K (m + 1) y b := fun a b hab =>
    Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (h_step_38577 hab hw)
  have h_step_3455 : ∀ n : ℕ, ∃ q ∈ submoduleDef_114 p K (m + 1) aux_sym_5862 (n * e : ℕ),
      ∃ β ∈ 𝔅 * submoduleDef_114 p K (m + 1) y (((4 * (m + 1) * d : ℕ) + e) + n * (e + 1) : ℝ),
        z ^ e = z ^ (e + n) * q + β := by
    intro n
    induction n with
    | zero => exact ⟨1, by simpa using aux_sym_9572, 0, Submodule.zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq, β, hβ, h_step_50983⟩ := ih
      obtain ⟨k, hk⟩ : ∃ k, k = e + n - s₀ 0 := ⟨_, rfl⟩
      have h_step_18704 := hle s₀ hs₀
      have aux_sym_6640 : z ^ (e + n) = z ^ k * z ^ s₀ 0 := by rw [← pow_add]; congr 1; omega
      have aux_sym_969 : z ^ (e + (n + 1)) = z ^ k * z ^ (s₀ 0 + 1) := by rw [← pow_add]; congr 1; omega
      refine ⟨-((h.coeff s₀)⁻¹ • (w₀ * q)), ?_,
        β + (h.coeff s₀)⁻¹ • (z ^ k * q * aeval (fun _ : Fin 1 => z) h), ?_, ?_⟩
      · refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
        refine h_step_20928 ?_ (h_step_55750 _ _ _ _ h_step_21449 hq)
        push_cast
        exact le_of_eq (by ring)
      · have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
        refine Submodule.add_mem _ (h_step_9834 _ _ ?_ hβ) (Submodule.smul_mem _ _ ?_)
        · push_cast
          linarith
        · have aux_sym_6646 : z ^ k * q ∈ submoduleDef_114 p K (m + 1) y ((k : ℝ) + (n * e : ℕ)) :=
            h_step_46457 _ _ _ _ (hTY _ (h_step_36618 k)) (hTY _ hq)
          refine h_step_9834 _ _ ?_ (mem_of_submodule_lem_50 _ h_step_46457 𝔅 aux_sym_6646 h_step_21811)
          have hk' : (k : ℝ) ≤ e + n := by exact_mod_cast (by omega : k ≤ e + n)
          have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          push_cast at hk' ⊢
          linarith
      · rw [h_step_50983, aux_sym_6640, aux_sym_969, hH]
        have hai : algebraMap K S (h.coeff s₀)⁻¹ * algebraMap K S (h.coeff s₀) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
        simp only [Algebra.smul_def]
        linear_combination (-(z ^ k * z ^ s₀ 0 * q)) * hai
  obtain ⟨q, hq, β, hβ, h_step_50983⟩ := h_step_3455 t
  have hxz : ∀ n : ℕ, (x l).coeff 0 ^ (n * p ^ m) = z ^ n := fun n => by
    rw [h_step_4499, ← pow_mul, mul_comm]
  rw [hxz, hxz, h_step_50983]
  obtain ⟨G, h_step_23409⟩ : ∃ G, G = aux_sym_217 (m + 2) 2 d := ⟨_, rfl⟩
  rw [← h_step_23409] at hG ⊢
  have hN : 4 * (m + 1) * d + e + t * (e + 1) ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e + 1 ≤ G by omega)
    nlinarith
  have hN' : t * e ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e ≤ G by omega)
    nlinarith
  refine Submodule.add_mem_sup (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_) ?_
  · have := h_step_20928 (show ((t * e : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) from
      by exact_mod_cast hN') hq
    rwa [h_step_9282] at this
  · refine (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (hYX _ (h_step_38577 ?_ hw))) hβ
    have hR : ((4 * (m + 1) * d + e + t * (e + 1) : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast at hR ⊢
    linarith

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036

theorem aux_lem_18477 : submoduleIUnionDef := by
  intro K S φ _ _ _ 𝒪 𝓡 𝓕 len G h1 hG hlast
  refine ⟨fun a => Submodule.span K (⋃ b < a, G b), by simp, fun a ha => ⟨?_, fun f => ?_⟩, hlast⟩
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    exact (hG b (by omega) y hy).1
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · have h_step_32025 : y ∈ Submodule.span K (⋃ b < a, G b) :=
        Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨b, hb, hy⟩)
      have hmul := Submodule.mul_mem_mul (Submodule.mem_sup_left h_step_32025 : y ∈ _ ⊔ 𝓡) h1
      rw [mul_one] at hmul
      exact Submodule.mem_sup_right hmul
    · exact (hG b ha y hy).2 f

end aux_sym_5167.AuxNs1036

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 aux_sym_8070)

namespace AuxNs3842

private theorem aux_le_lem_8080 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ}
    (h : t' ≤ t) :
    submoduleDef_52 p dep K 1 t ≤ submoduleDef_52 p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem aux_lem_15830 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ}
    (h : k ≤ k') :
    submoduleDef_45 p dep K 1 k ≤ submoduleDef_45 p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem le_of_prime_lem_85 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : aux_sym_3628 p κ (AuxNs536 K n ι)) :
    aux_sym_8070 p K n t k r ≤ aux_sym_8070 p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (aux_le_lem_8080 ht) (aux_lem_15830 (by exact_mod_cast hk)))

end AuxNs3842

open AuxNs3842 in
theorem aux_lem_9367 : AuxNs3842 := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (le_of_prime_lem_85 p K (m + 1) (by exact_mod_cast hθ) hk _)
    (aux_lem_15830 (by exact_mod_cast hk)) hQ⟩

end aux_sym_5167.AuxNs1036

end

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391

theorem aux_sym_9186 : primeDef_171 := by
  intro p _ m K S ι _ _ _ _ _ x Q
  show ev K _ _ Q = ev K _ _ Q
  have h : (fun l => WittVector.map (C : S →+* AuxStruct4 S fun _ : ι => m + 1) (x l) +
      ∑ k, WittVector.map C ((1 : Matrix ι ι (WittVector p S)) l k) * aux_sym_3790 p
          (fun _ : ι => m + 1) S k) =
      aux_sym_3628.map (C : S →+* AuxStruct4 S fun _ : ι => m + 1) x + aux_sym_3790 p _ S := by
    funext l
    simp only [Matrix.one_apply, apply_ite (WittVector.map _), map_one, map_zero, ite_mul, one_mul,
        zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]
    rfl
  exact congrArg (fun y => ev K _ y Q) h

end aux_sym_5167.AuxNs1036

end

namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs108

namespace AuxNs5209

private noncomputable def auxDef_4 (d : ℕ) : AuxNs455 (Fin d) 0 :=
  AuxNs455.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem finset_mem_lem_20 (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (auxDef_4 d).e Finset.univ := by
  simp only [auxDef_4, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem aux_lem_28031 (d : ℕ) : (auxDef_4 d).AuxNs32 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [auxDef_4, aux_sym_388]

private theorem eq_of_number_field_lem_65 (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    aux_decl_136 c = 1 := by
  simp [aux_decl_136]

private theorem aux_lem_29177 (k : Type) [Field k] (d : ℕ) (c : (auxDef_4 d).γ → k)
    (a : Fin d → k) : auxDef_13735 (auxDef_4 d) c a := by
  refine ⟨fun i hi => absurd (finset_mem_lem_20 d i) hi, fun v aux_sym_6589 _ => funext fun l => aux_sym_6589 l (finset_mem_lem_20 d l)⟩

end AuxNs5209

open AuxNs5209 in
theorem aux_lem_32647 : AuxNs5209 := fun k _ _ d =>
  ⟨auxDef_4 d, Empty.elim, rfl, aux_lem_28031 d, eq_of_number_field_lem_65 k _, aux_lem_29177 k d _⟩

end aux_sym_5167.AuxNs1036
