import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Valuation.ValuationPolyMatrix3

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_7922
open aux_sym_6671.aux_sym_2902 hiding k
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902.AuxStruct26 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs462.T
open aux_sym_6671.AuxNs6498 (aux_sym_10430 aux_sym_79 auxDef_501 aux_sym_360 auxDef_8790 AuxStruct76)
variable {T : aux_sym_6157} {D D' : AuxStruct54} {o : AuxNs895 T D} {α : aux_sym_9930 D'.n D.n ℚ} {C : D'.AuxNs171} {m : T.aux_sym_6412} {x : T.X} {g g' : T.G} {γ γ' : aux_sym_5527 D'.n}
theorem aux_lem_5443 {ℱ : ℕ → ℕ} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (sp : aux_sym_4729.M.auxDef_7853 ℱ) : aux_sym_4729.M.auxDef_5076 (aux_sym_4729.aux_sym_8270 ℱ) := fun T m R h =>
  let ⟨π, s, _, _, _, _, k⟩ := sp T m R h
  aux_sym_4729.M.of_prime_lem_133 (k _ le_rfl).2 (fun _ _ hp _ a => ⟨hp, _, π, s, (k _ le_rfl).1, a.1⟩) (aux_sym_10862.aux_sym_4537 2)
theorem aux_lem_25045 (S : aux_sym_10109) : aux_sym_4729.M.complexDef_179 S := by
  rintro D C _ T o m R z₀ rfl σ y y' u N A z k p lv l c
  have is := z₀.is
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := aux_lem_29370 T D D o 1 C m z₀.sz.2.2.2.2 is
  have mk := z₀.aux_sym_1274
  obtain ⟨Φ, aux_sym_3644, aux_sym_403, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have aux_sym_5578 : ∀ {x x'}, T.aux_sym_8306 σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.aux_sym_961 i g (l.le a), aux_sym_403]
  have key : ∀ x x' v, C.AuxNs1714 σ (aux_sym_283 (D' := D) o 1 x) (aux_sym_283 (D' := D) o 1 x') v → aux_sym_2711 (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.aux_sym_8306 σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (aux_lem_30736 b (aux_lem_4726 c))
    simpa [aux_sym_1362 fun i => (aux_sym_5578 q i).trans (e i).symm] using q
  refine ⟨Φ, aux_sym_3644, aux_sym_403, fun f r g a => aux_eq_lem_11073 fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := aux_mem_lem_1806 aux_lem_419 (T := auxDef_13783 C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (aux_sym_6691 x').1
  obtain ⟨x, rfl, -⟩ := aux_sym_8407 _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.aux_sym_5807 _).1 (inv_mem a)
  have aux_sym_7014 : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [aux_sym_4673, ← aux_sym_5578 q i]
  rw [← aux_sym_2531 (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (aux_lem_30736 e c) aux_sym_7014 _ (m.aux_sym_7997.1 (l.aux_sym_472 ⊤ a (aux_sym_5613 r))).1, aux_eq_lem_303, aux_eq_lem_303]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (aux_lem_22516 γ.mul_inv (aux_lem_30736 e c)) (fun i => by rw [aux_eq_lem_3534 (inv_mem a), aux_eq_lem_3534 (inv_mem a), aux_sym_7014]) f r).symm
  rw [aux_eq_lem_8286 w, aux_eq_lem_8286 w, aux_eq_lem_2869, aux_eq_lem_2869]
  exact aux_lem_18143 ((aux_lem_419 _ (auxDef_13783 C) _ _ _ _ n).2.2.1 γ t).2 t
end aux_sym_6671.aux_sym_7922
namespace aux_sym_6671.aux_sym_7922
open aux_sym_6671.aux_sym_2902 hiding k
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902.AuxStruct26 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs462.T
open aux_sym_6671.AuxNs6498 (aux_sym_10430 aux_sym_79 auxDef_501 aux_sym_360 auxDef_8790 AuxStruct76 aux_sym_5458)
theorem aux_lem_23125 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (fr : auxDef_595) (ta : auxDef_3080) (st : auxDef_13006) (aux_sym_1028 : primeComplexDef_21) (aux_sym_4002 : complexDef_179) (aux_sym_6786 : primeDef_35)
    (aux_sym_9439 : aux_sym_4729.M.AuxNs3205 ℱ S) (sg : aux_sym_4729.M.auxDef_5076 ℱ) (aux_sym_10991 : aux_sym_4729.M.auxDef_3777 ℱ) (hk : aux_sym_4729.M.auxDef_5151 ℱ S) : aux_sym_4729.M.auxDef_11869 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := aux_sym_10862.aux_sym_78 s₀.1
  have := s₀.2.1.1
  obtain ⟨T, o, m, z₀⟩ := aux_sym_9439.aux_sym_8248 e₀ s₀ aux_sym_4729.M.aux_sym_862
  have is := z₀.is
  obtain ⟨aux_sym_8407, aux_sym_6691, -, -, aux_sym_7089⟩ := aux_sym_1028 T D D o 1 C m (aux_sym_6640 D) is
  obtain ⟨ζ, aux_sym_3384, aux_sym_4002⟩ := aux_sym_4002 T D D o 1 C m (aux_sym_6640 D) is
  obtain ⟨c, cm, cs⟩ := (aux_sym_10991 D R s₀).1
  obtain ⟨x₀, q, xs⟩ := (hk _ T D D o 1 3 m z₀.aux_sym_9570).2 c cm cs
  obtain rfl : aux_sym_283 (D' := D) o 1 x₀ = c := q
  have r₀ := xs.aux_sym_138
  refine aux_sym_4729.M.of_prime_lem_133 (aux_sym_4729.M.aux_lem_9917 (sg T m _ z₀.aux_decl_170) (aux_sym_4729.M.aux_lem_9917 xs.aux_sym_283 (aux_sym_4729.M.aux_mem_lem_972 aux_sym_10862 R D.n three_pos))) ?_
  rintro p V hp - ⟨aux_sym_1573, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := aux_sym_6786 D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, aux_sym_3843⟩ : ∃ x, aux_sym_283 o 1 x = y ∧ m.AuxNs243 aux_sym_4014 x ∧ m.aux_sym_3628 V x := by
    obtain ⟨x, rfl, r⟩ := aux_sym_8407 y al.1
    obtain ⟨t, a, b⟩ := complex_exists_lem_20 (r al) (((aux_sym_6691 x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, aux_sym_2531 t x, b, a⟩
  refine ⟨insert ζ (s ∪ aux_sym_10951 C 3 (aux_sym_283 o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := aux_exists_lem_509 aux_sym_1524 three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have aux_sym_4257 := aux_lem_24486 a3 (aux_lem_21119 q j)
  have h_step_5413 := aux_lem_24486 a3 aux_sym_4257
  obtain ⟨A, lv, l, aux_sym_9982⟩ := aux_sym_7089 _ aux_sym_4257.1 (Dvd.intro _ rfl)
  have aux_sym_4369 := ta T m V p aux_sym_1573 A l (aux_sym_9982 p hp aux_sym_4257)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ h_step_5413).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, aux_sym_3644, aux_sym_403, co, mv⟩ := aux_sym_4002 σ _ _ u₀ _ A (f ζ (by simp) aux_sym_3384) k₀ aux_sym_4257.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (auxDef_13783 C).tot _ σ _ _ u₀ h_step_5413.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := aux_lt_lem_509 k k'
  obtain ⟨g, hg⟩ := (aux_sym_1028 T D D o 1 C m (aux_sym_6640 D) is).2.2.1 _ _ (aux_exists_lem_302 b).choose_spec
  have a := (is.aux_sym_5807 g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (aux_sym_653 hg x ▸ k') (aux_lem_30736 c' c₀) fun i => (aux_eq_lem_3534 a i).trans (f _ (by simp) (aux_lem_29301 r _)).symm
  have := aux_sym_8451 (aux_mem_lem_1964 lv hg ((fr T m V p aux_sym_1573 A).1 l.op l.le aux_sym_4369 g a x ⟨aux_sym_3843.smul a, aux_sym_3843, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (aux_lem_29301 r b) (aux_mem_lem_769 aux_sym_3843.1 t)) ((st T m V p aux_sym_1573 A σ Φ x₀ l aux_sym_4369 aux_sym_3644 i aux_sym_403 co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (aux_lem_29301 r₀ _)).symm) b t).2.2 _ (aux_sym_3843.smul a))
    rwa [map_sub (T.ev _), m1 b (m.aux_sym_7997.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have h_step_25864 : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (aux_lem_11859 (aux_sym_6375 k) h_step_5413.1 h_step_25864).2 (aux_lem_20453 (aux_sym_9260 (Dvd.intro_left _ rfl) this) (aux_sym_9260 h_step_25864 (aux_lem_30736 (aux_lem_4726 (e _ h_step_5413.1)) (aux_lem_30736 c' c₀))))
theorem aux_lem_20605 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1403 : auxDef_899) (sp : aux_sym_4729.M.auxDef_10502 ℱ S) : aux_sym_4729.M.auxDef_5530 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := aux_sym_10862.aux_sym_78 s₀.1
  obtain ⟨q, _, q0, sp⟩ := sp D C R e₀ s₀
  have aux_sym_4257 := Nat.mul_pos three_pos q0
  have := aux_sym_10862.mul (ℱ R) (a := 3) (c := q)
  refine ⟨3 * q, by omega, aux_sym_4257, aux_sym_4729.M.of_prime_lem_133 sp fun p V hp _ sp h s y un => by_contra fun aux_sym_7974 => ?_⟩
  obtain ⟨k, _, hk⟩ := aux_sym_4696 (insert (C.ζ 3) s)
  obtain ⟨π, aux_sym_8905, p0, p1, hπ⟩ := aux_sym_4795 hp V h k
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  have al : ∀ y a, aux_sym_9507 C y → aux_sym_7644 (p := p) ⟨V, h⟩ C y a → IsAlgebraic ℚ a := fun y a u ⟨i, _, _, A, _, e⟩ =>
    mem_algebraicClosure_iff.1 (e ▸ prod_mem fun j _ => mem_algebraicClosure_iff.2 (u.2 j i))
  have key : ∀ n y a, aux_sym_3254 V C (3 * q) (insert (C.ζ 3) s) y → ¬ auxDef_8790 (p := p) ⟨V, h⟩ C y → aux_sym_7644 (p := p) ⟨V, h⟩ C y a →
      V.valuation a ≤ V.valuation π ^ 2 ^ n := fun n => by
    induction n with
    | zero =>
      intro y a u aux_sym_7974 dp
      have a1 := al y a u.1 dp
      obtain ⟨i, n, w, A, hA, rfl⟩ := dp
      have lt := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (prod_mem fun j (_ : j ∈ A) => w j)) fun e => aux_sym_7974 ⟨i, u.1.1, n, w, A, hA,
        (Finset.prod_eq_one_iff_of_le_one fun j _ => (V.valuation_le_one_iff _).2 (w j)).1 ((map_prod _ _ _).symm.trans e)⟩
      by_contra! c
      obtain ⟨σ, f, j, ne⟩ := aux_sym_9078.aux_sym_6397.aux_sym_4978 k (aux_sym_9078.aux_sym_6397.aux_lem_11536 aux_sym_9078.F.aux_lem_3728) V hp.ne_zero h a1 fun b m e => by
        obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
        rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
        rw [← e, e', ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ z p1] at c
        simp at c; omega
      obtain ⟨w, m, -⟩ := u.2 σ j ((hk σ).1 f)
      exact ne ((map_prod σ _ _).trans (Finset.prod_congr rfl fun l _ => aux_eq_lem_4433 three_pos dvd_rfl ((hk σ).1 f _
        (Finset.mem_insert_self _ _) (C.base 3 three_pos dvd_rfl).2) m (C.wf _ _ _ _ m).2.2.1 l i))
    | succ n ih =>
      intro y a u aux_sym_7974 dp
      obtain ⟨α, b, k, aux_sym_3338, le, aux_sym_6869⟩ := sp h y u.1.1 a dp
      have d : 3 * q ^ 2 ∣ (3 * q) ^ 2 := ⟨3, by ring⟩
      rw [pow_succ, pow_mul]
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (aux_lem_13670 aux_sym_1524 aux_sym_1403 k aux_sym_4257 (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (aux_lem_11859 (aux_sym_6375 m) (pow_pos aux_sym_4257 2) d).2 (aux_sym_9260 d (c 2))) (mt aux_sym_6869 aux_sym_7974) aux_sym_3338) 2)
  obtain ⟨j, n, w⟩ := ne_zero_of_complex_lem_82 V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.aux_sym_4076 y un.1.1
  have dp : aux_sym_7644 (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := aux_decl_198 hp V h (al _ _ un.1 dp) (aux_sym_9078.aux_sym_6397.of_complex_lem_325 k aux_sym_8905) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (aux_lem_2618 (Finset.subset_insert _ _) un) aux_sym_7974 dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))
end aux_sym_6671.aux_sym_7922
namespace aux_sym_6671.aux_sym_7922
open aux_sym_6671.aux_sym_2902 hiding k
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902.AuxStruct26 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.aux_sym_4702.aux_sym_6157.aux_sym_6412 aux_sym_6671.AuxNs462.T aux_sym_6671.AuxNs64
open aux_sym_6671.AuxNs6498 (aux_sym_10430 aux_sym_79 auxDef_501 aux_sym_360 auxDef_8790 AuxStruct76 aux_sym_5458 AuxNs5212 aux_sym_9369)
variable {T : aux_sym_6157} {D D' E : AuxStruct54} {o : AuxNs895 T D} {m m' : T.aux_sym_6412} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}
theorem aux_lem_2508 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : F.auxDef_6035) (aux_sym_4565 : auxDef_13982) (fr : auxDef_595) (ta : auxDef_3080) (bv : complexDef_114) (h2 : auxDef_11297) (aux_sym_1028 : primeComplexDef_21)
    (aux_sym_6691 : complexDef_137) (aux_sym_1403 : auxDef_899) (aux_sym_6786 : primeDef_35) (aux_sym_9439 : aux_sym_4729.M.auxDef_13342 ℱ S) (d1 : aux_sym_4729.M.AuxNs3205 ℱ S) (sg : aux_sym_4729.M.auxDef_5076 ℱ) (aux_sym_6253 : aux_sym_4729.M.auxDef_11869 ℱ S) (dl : aux_sym_4729.M.auxDef_5530 ℱ S) : aux_sym_4729.M.auxDef_8567 (aux_sym_4729.aux_sym_8270 ℱ) S := by
  classical
  intro D D' R s₀ s₁
  have := aux_sym_10862.aux_sym_78 s₀.1
  have := s₀.2.1.1
  have aux_sym_2926 : ∀ D D' : AuxStruct54, aux_sym_4729.aux_sym_2788 D R → aux_sym_4729.aux_sym_2788 D' R → aux_sym_4729.Ab (ℱ (ℱ R)) fun p V => ∀ h d α y, aux_sym_10430 D D' d α → aux_sym_9507 (S.C D) y → auxDef_8790 (p := p) ⟨V, h⟩ (S.C D) y →
      auxDef_8790 (p := p) ⟨V, h⟩ (S.C D') (aux_sym_79 α y) := fun D D' s₀ s₁ => by
    have := s₀.2.1.1
    obtain ⟨Q, _, q, k⟩ := dl D' _ R rfl s₁
    refine aux_sym_4729.M.of_prime_lem_133 (aux_sym_4729.M.aux_lem_9917 (aux_sym_6253 D _ R rfl s₀) (aux_sym_4729.M.aux_lem_9917 k (aux_sym_4729.M.aux_mem_lem_972 aux_sym_10862 (ℱ R) D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
    obtain ⟨s, u⟩ := a h y al it
    have aux_sym_838 := Nat.mul_pos three_pos (pow_pos e.1 2)
    refine b h (insert ((S.C D').ζ 3) (s ∪ aux_sym_10951 (S.C D) (3 * d ^ 2) y)) _ (aux_lem_13670 aux_sym_1524 aux_sym_1403 e q (Finset.mem_insert_self _ _)
      (aux_lem_2618 (fun a t => by simp [t]) (u Q c)) fun σ w f n _ => ?_)
    obtain ⟨w', n', c'⟩ := aux_exists_lem_509 aux_sym_1524 aux_sym_838 (Dvd.intro _ rfl) al fun a t => f a (by simp [t])
    exact aux_lem_30736 (aux_lem_29374 aux_sym_4565 n' n aux_sym_838) c'
  have lv : ∀ {T D D' o α C m}, (∃ d, aux_sym_10430 D D' d α) → Is (T := T) (D := D) (D' := D') o α C 3 m → ∀ {p} (v : aux_sym_360 p) {N}, AuxStruct77 m v.V p →
      N ∈ auxDef_501 D'.n p → 3 ∣ N → ∃ A, AuxNs5727 o α N A ∧ m.AuxNs34 A ∧ m.aux_sym_9612 v.V A ∧ ∀ x x', aux_sym_5458 v C N 0 (aux_sym_283 o α x) (aux_sym_283 o α x') ↔
        ∃ s s' : ℂˣ, m.aux_sym_2711 v.V A (s • x) (s' • x') := fun h is p v N aux_sym_1573 al t =>
    let ⟨A, a, b, c⟩ := (aux_sym_1028 _ _ _ _ _ _ _ h is).2.2.2.2 N al.1 t
    have e := ta _ _ _ _ aux_sym_1573 A b (c p aux_sym_1573.1 al)
    ⟨A, a, b, e, aux_sym_6691 _ _ _ _ _ _ _ h is p v N A aux_sym_1573 al.1 t a e⟩
  have t1 : aux_sym_4729.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ M ∈ auxDef_501 D.n p, AuxNs5212 (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, z₀⟩ := d1.aux_sym_8248 rfl s₀ aux_sym_4729.M.aux_sym_862
    have is := z₀.is
    obtain ⟨c1, -, aux_sym_10146, -⟩ := aux_sym_1028 T D D o 1 _ m (aux_sym_6640 D) is
    refine aux_sym_4729.M.of_prime_lem_133 (aux_sym_4729.M.aux_lem_9917 (sg T m _ z₀.sz.2.2.2.1) (aux_sym_4729.M.aux_mem_lem_972 aux_sym_10862 R D.n three_pos)) fun p V _ _ ⟨aux_sym_1573, a3⟩ h M al y y' sp => ?_
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    obtain ⟨A₀, l₀, -, -, k₀⟩ := lv (aux_sym_6640 D) is ⟨V, h⟩ aux_sym_1573 a3 dvd_rfl
    obtain rfl : A₀ = m.Γ := Subgroup.ext fun g => (l₀ g).trans (is.aux_sym_5807 g).symm
    obtain ⟨A, l, n, aux_sym_4369, k⟩ := lv (aux_sym_6640 D) is ⟨V, h⟩ aux_sym_1573 (aux_lem_24486 a3 al) (Dvd.intro _ rfl)
    refine ⟨?_, fun γ a sp => ⟨?_, fun z i _ j => ⟨∑ r, AuxNs6498.aux_decl_38 (aux_sym_3395 γ.1 - 1) j r * z r, sum_mem fun r _ => mul_mem ?_ (i r), by
      rw [pow_zero, one_mul]; rfl⟩⟩⟩
    · obtain ⟨s, s', c⟩ := (k₀ x x').1 sp
      obtain ⟨g, a, c⟩ := (fr T m V p aux_sym_1573 A).2 n _ _ c
      obtain ⟨γ, b, e⟩ := (is.aux_sym_5807 g).1 a
      exact ⟨γ, b, aux_sym_653 e x ▸ (k _ _).2 ⟨s, s', T.aux_sym_1126 g s x ▸ c⟩⟩
    · obtain ⟨g, e⟩ := aux_sym_10146 _ _ (aux_exists_lem_302 a).choose_spec
      have b := (is.aux_sym_5807 g).2 ⟨γ, a, e⟩
      obtain ⟨s, s', c⟩ := (k (g • x) x).1 ((aux_sym_653 e x).symm ▸ sp)
      exact aux_mem_lem_1964 l e ((fr T m V p aux_sym_1573 A).1 n.op n.le aux_sym_4369 g b _ (aux_lem_29948 n.le b c))
    · by_cases c : j = r <;> simp [c, one_apply, sub_mem]
  have t2 : aux_sym_4729.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → auxDef_8790 (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, _, q, k⟩ := dl D _ R rfl s₀
    exact aux_sym_4729.M.of_prime_lem_133 (aux_sym_4729.M.aux_lem_9917 k (aux_sym_4729.M.aux_mem_lem_972 aux_sym_10862 (ℱ R) D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := aux_sym_6786 D (S.C D) y p ⟨V, h⟩ (((aux_sym_1033 D).2.1 y i).2 z) hp; a h s y (u Q b)
  have aux_sym_9222 : aux_sym_4729.Ab (ℱ (ℱ R)) fun p V => ∀ h d α, aux_sym_10430 D D' d α → (∀ y, auxDef_8790 (p := p) ⟨V, h⟩ (S.C D) y → auxDef_8790 (p := p) ⟨V, h⟩ (S.C D') (aux_sym_79 α y)) ∧
      ∀ M ∈ auxDef_501 D.n p, d ∈ auxDef_501 D.n p → ∀ y y', aux_sym_5458 (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        aux_sym_5458 (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (aux_sym_79 α y) (aux_sym_79 α y') := by
    by_cases ex : ∃ α d, aux_sym_10430 D D' d α
    swap
    · exact aux_sym_4729.M.aux_lem_20271 fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : AuxStruct54, aux_sym_9930 E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := aux_sym_9439 D R 2 (fun i => (P i).1) (fun i => (P i).2) (fun _ => 3) two_pos (by omega) s₀
      (Fin.forall_fin_two.2 ⟨⟨aux_sym_6640 D, s₀, aux_sym_4729.M.aux_sym_862⟩, h₀, s₁, aux_sym_4729.M.aux_sym_862⟩)
    obtain ⟨m, z₀⟩ : ∃ m, aux_sym_4729.M.AuxStruct101 (ℱ R) o 1 (S.C D) 3 m := k 0
    obtain ⟨m', z₁⟩ : ∃ m, aux_sym_4729.M.AuxStruct101 (ℱ R) o α₀ (S.C D') 3 m := k 1
    clear k P
    have is := z₀.is
    have is' := z₁.is
    obtain ⟨c1, c2, -⟩ := aux_sym_1028 T D D o 1 _ m (aux_sym_6640 D) is
    obtain ⟨-, h_step_50428, -⟩ := aux_sym_1028 T D D' o α₀ _ m' h₀ is'
    refine aux_sym_4729.M.of_prime_lem_133 (aux_sym_4729.M.aux_lem_9917 (aux_sym_4729.M.aux_lem_9917 (sg T m _ z₀.sz.2.2.2.1) (sg T m' _ z₁.sz.2.2.2.1)) (aux_sym_4729.M.aux_lem_9917 (aux_sym_4729.M.aux_lem_9917 (aux_sym_2926 D D' s₀ s₁) (aux_sym_2926 D' D s₁ s₀)) (aux_sym_4729.M.aux_mem_lem_972 aux_sym_10862 R D.n three_pos)))
      fun p V _ _ ⟨⟨aux_sym_1573, aux_sym_8178⟩, ⟨f, f'⟩, a3⟩ h d α k => ?_
    obtain ⟨β₀, k₀, -, j₀⟩ := aux_eq_lem_13270 h₀.choose_spec
    obtain ⟨β, k', j, -⟩ := aux_eq_lem_13270 k
    obtain ⟨g, e⟩ := (o.inj.2 _).2 (aux_lem_5129 k k₀)
    have e1 : α₀ * o.mat g = α * (1 : aux_sym_5046 D.n ℚ) := by rw [e, ← Matrix.mul_assoc, j₀, Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : aux_sym_5046 D.n ℚ) * o.mat g⁻¹ = β * α₀ := by
      rw [← j, ← Matrix.mul_one α, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have w := (bv T m m' V p g aux_sym_1573 fun x r a => ((h_step_50428 _).2.2.2 p ⟨V, h⟩).2 ((aux_eq_lem_8286 e1 x).symm ▸ f h d α _ k ((c2 x).2.1 r)
      (((c2 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have w' := (bv T m' m V p g⁻¹ aux_sym_8178 fun x r a => ((c2 _).2.2.2 p ⟨V, h⟩).2 ((aux_eq_lem_8286 e2 x).symm ▸ f' h d β _ k' ((h_step_50428 x).2.1 r)
      (((h_step_50428 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have q : ∀ x, (∃ s : ℂˣ, m.aux_sym_3628 V (s • x)) ↔ ∃ s : ℂˣ, m'.aux_sym_3628 V (s • g • x) := fun x =>
      ⟨fun ⟨s, a⟩ => let ⟨t, b⟩ := w _ a; ⟨t * s, by rwa [mul_smul, ← T.aux_sym_1126 g s]⟩,
        fun ⟨s, a⟩ => let ⟨t, b⟩ := w' _ a; ⟨t * s, by rwa [T.aux_sym_1126, inv_smul_smul, ← mul_smul] at b⟩⟩
    refine ⟨fun y it => ?_, fun M al ad y y' sp => ?_⟩
    · obtain ⟨x, rfl, -⟩ := c1 y it.choose_spec.1
      exact aux_eq_lem_8286 e1 x ▸ ((h_step_50428 _).2.2.2 p ⟨V, h⟩).1 ((q x).1 (((c2 x).2.2.2 p ⟨V, h⟩).2 it))
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    have n := (aux_lem_9989 k).2.1
    obtain ⟨A, l, n1, aux_sym_4369, aux_sym_7635⟩ := lv (aux_sym_6640 D) is ⟨V, h⟩ aux_sym_1573 (aux_lem_24486 (aux_lem_24486 a3 al) (aux_lem_21119 ad 2)) ((Dvd.intro _ rfl).mul_right _)
    obtain ⟨A', l', aux_sym_6544, -, aux_sym_4725⟩ := lv h₀ is' ⟨V, h⟩ aux_sym_8178 (n ▸ aux_lem_24486 a3 al) (Dvd.intro _ rfl)
    obtain ⟨B, l'', aux_sym_1186, et', -⟩ := lv h₀ is' ⟨V, h⟩ aux_sym_8178 (n ▸ aux_lem_24486 a3 (aux_lem_21119 ad 2)) (Dvd.intro _ rfl)
    obtain ⟨s, s', c⟩ := (aux_sym_7635 x x').1 sp
    rw [← aux_eq_lem_8286 e1, ← aux_eq_lem_8286 e1]
    refine (aux_sym_4725 _ _).2 ⟨s, s', ?_⟩
    rw [← T.aux_sym_1126, ← T.aux_sym_1126]
    exact aux_lem_26826 (h2 T m m' V p g A B o.can.1 aux_sym_1573 aux_sym_8178 n1.le aux_sym_1186.le aux_sym_4369 et' (fun a r => aux_sym_6544.le (aux_mem_lem_1071 e1 k l l' a r))
      (by simpa only [inv_inv] using aux_mem_lem_1071 e2 k' l'' is.aux_sym_5807) q) (aux_mem_lem_1071 e1 k l l') c
  refine aux_sym_4729.M.of_prime_lem_76 (aux_sym_4729.M.aux_lem_24926 (aux_sym_4729.M.aux_lem_9917 t1 (aux_sym_4729.M.aux_lem_9917 t2 aux_sym_9222))) fun p v hp ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ => ?_
  exact ⟨fun M al => ⟨aux_sym_8407 v.lt M al, fun d ad α y y' k => (aux_sym_5404 v.lt d α k).2 M al ad y y'⟩, fun d α y k => (aux_sym_5404 v.lt d α k).1 y, aux_sym_6691 v.lt⟩
end aux_sym_6671.aux_sym_7922
