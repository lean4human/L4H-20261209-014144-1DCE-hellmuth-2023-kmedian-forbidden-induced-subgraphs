import Target
import Mathlib.Tactic.FinCases

universe u

private noncomputable def h1dce {V : Type u} (G : SimpleGraph V) (μ v : V) : ℕ :=
  G.dist μ v

private def le1dce {V : Type u} (G : SimpleGraph V) (μ a b : V) : Prop :=
  h1dce G μ a + G.dist a b = h1dce G μ b

private lemma dist_triangle_1dce {V : Type u} {G : SimpleGraph V}
    (hG : G.Connected) (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p, hp⟩ := (hG u v).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hG v w).exists_walk_length_eq_dist
  calc
    G.dist u w ≤ (p.append q).length := G.dist_le (p.append q)
    _ = p.length + q.length := SimpleGraph.Walk.length_append p q
    _ = G.dist u v + G.dist v w := by rw [hp, hq]

private lemma adj_symm_1dce {V : Type u} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) : G.Adj v u :=
  (G.adj_comm u v).mp h

private lemma adj_dist_one_1dce {V : Type u} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) : G.dist u v = 1 :=
  G.dist_eq_one_iff_adj.mpr hadj

private lemma dist_eq_zero_iff_1dce {V : Type u} {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} : G.dist u v = 0 ↔ u = v := by
  constructor
  · intro h
    rcases (G.dist_eq_zero_iff_eq_or_not_reachable).mp h with rfl | hnr
    · rfl
    · exact (hnr (hG u v)).elim
  · rintro rfl
    exact G.dist_self

private lemma exists_step_left_1dce {V : Type u} {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (hpos : 0 < G.dist u v) :
    ∃ w : V, G.Adj u w ∧ G.dist w v + 1 = G.dist u v := by
  obtain ⟨p, hp⟩ := (hG u v).exists_walk_length_eq_dist
  cases p with
  | nil =>
    rw [SimpleGraph.Walk.length_nil] at hp
    omega
  | @cons _ w _ hadj q =>
    refine ⟨w, hadj, ?_⟩
    have h1 : G.dist w v ≤ q.length := G.dist_le q
    have h2 : G.dist u v ≤ G.dist u w + G.dist w v := dist_triangle_1dce hG u w v
    have h3 : G.dist u w = 1 := adj_dist_one_1dce hadj
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

private lemma exists_step_right_1dce {V : Type u} {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (hpos : 0 < G.dist u v) :
    ∃ w : V, G.Adj w v ∧ G.dist u w + 1 = G.dist u v := by
  have hpos' : 0 < G.dist v u := by rwa [G.dist_comm]
  obtain ⟨w, hadj, hlen⟩ := exists_step_left_1dce hG hpos'
  refine ⟨w, adj_symm_1dce hadj, ?_⟩
  rw [G.dist_comm (u := u) (v := w), G.dist_comm (u := u) (v := v)]
  exact hlen

private lemma h_ne_of_adj_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ : V}
    (hμ : hellmuthIsMedico G μ) {u v : V} (hadj : G.Adj u v) :
    h1dce G μ u ≠ h1dce G μ v := by
  intro heq
  obtain ⟨m, hm, _⟩ := hμ u v
  rcases hm with ⟨h1, h2, h3⟩
  rw [adj_dist_one_1dce hadj] at h3
  have hcases : G.dist u m = 0 ∨ G.dist m v = 0 := by omega
  rcases hcases with h0 | h0
  · have hmu : u = m := (dist_eq_zero_iff_1dce hG).mp h0
    subst hmu
    rw [adj_dist_one_1dce hadj] at h2
    dsimp [h1dce] at heq
    omega
  · have hmv : m = v := (dist_eq_zero_iff_1dce hG).mp h0
    subst hmv
    rw [G.dist_comm (u := m) (v := u), adj_dist_one_1dce hadj] at h1
    dsimp [h1dce] at heq
    omega

private lemma h_diff_one_of_adj_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ : V}
    (hμ : hellmuthIsMedico G μ) {u v : V} (hadj : G.Adj u v) :
    h1dce G μ u + 1 = h1dce G μ v ∨ h1dce G μ v + 1 = h1dce G μ u := by
  have hne := h_ne_of_adj_1dce hG hμ hadj
  have h1 : G.dist μ v ≤ G.dist μ u + G.dist u v := dist_triangle_1dce hG μ u v
  have h2 : G.dist μ u ≤ G.dist μ v + G.dist v u := dist_triangle_1dce hG μ v u
  rw [adj_dist_one_1dce hadj] at h1
  rw [adj_dist_one_1dce (adj_symm_1dce hadj)] at h2
  dsimp [h1dce] at hne ⊢
  omega

private lemma le_refl_1dce {V : Type u} {G : SimpleGraph V} {μ : V} (a : V) :
    le1dce G μ a a := by
  dsimp [le1dce]
  rw [G.dist_self]
  omega

private lemma le_antisymm_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ a b : V}
    (h1 : le1dce G μ a b) (h2 : le1dce G μ b a) : a = b := by
  dsimp [le1dce] at h1 h2
  have h0 : G.dist a b = 0 := by omega
  exact (dist_eq_zero_iff_1dce hG).mp h0

private lemma le_trans_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ a b c : V}
    (h1 : le1dce G μ a b) (h2 : le1dce G μ b c) : le1dce G μ a c := by
  dsimp [le1dce, h1dce] at h1 h2 ⊢
  have ht1 : G.dist μ c ≤ G.dist μ a + G.dist a c := dist_triangle_1dce hG μ a c
  have ht2 : G.dist a c ≤ G.dist a b + G.dist b c := dist_triangle_1dce hG a b c
  omega

private lemma le_of_adj_of_lt_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ : V}
    (hμ : hellmuthIsMedico G μ) {u v : V} (hadj : G.Adj u v) (hlt : h1dce G μ u < h1dce G μ v) :
    le1dce G μ u v := by
  have hd := h_diff_one_of_adj_1dce hG hμ hadj
  dsimp [le1dce]
  rw [adj_dist_one_1dce hadj]
  omega

private lemma adj_of_le_of_succ_1dce {V : Type u} {G : SimpleGraph V} {μ u v : V}
    (hle : le1dce G μ u v) (hsucc : h1dce G μ u + 1 = h1dce G μ v) : G.Adj u v := by
  dsimp [le1dce] at hle
  have h1 : G.dist u v = 1 := by omega
  exact G.dist_eq_one_iff_adj.mp h1

private lemma exists_upper_cover_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ u v : V}
    (hle : le1dce G μ u v) (hlt : h1dce G μ u < h1dce G μ v) :
    ∃ w : V, G.Adj u w ∧ le1dce G μ w v ∧ h1dce G μ w = h1dce G μ u + 1 := by
  dsimp [le1dce] at hle
  have hpos : 0 < G.dist u v := by omega
  obtain ⟨w, hadj, hlen⟩ := exists_step_left_1dce hG hpos
  have ht1 : G.dist μ w ≤ G.dist μ u + G.dist u w := dist_triangle_1dce hG μ u w
  have ht2 : G.dist μ v ≤ G.dist μ w + G.dist w v := dist_triangle_1dce hG μ w v
  rw [adj_dist_one_1dce hadj] at ht1
  dsimp [h1dce] at hle hlt ⊢
  refine ⟨w, hadj, ?_, ?_⟩
  · dsimp [le1dce, h1dce]; omega
  · omega

private lemma exists_lower_cover_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ u v : V}
    (hle : le1dce G μ u v) (hlt : h1dce G μ u < h1dce G μ v) :
    ∃ w : V, le1dce G μ u w ∧ G.Adj w v ∧ h1dce G μ w + 1 = h1dce G μ v := by
  dsimp [le1dce] at hle
  have hpos : 0 < G.dist u v := by omega
  obtain ⟨w, hadj, hlen⟩ := exists_step_right_1dce hG hpos
  have ht1 : G.dist μ w ≤ G.dist μ u + G.dist u w := dist_triangle_1dce hG μ u w
  have ht2 : G.dist μ v ≤ G.dist μ w + G.dist w v := dist_triangle_1dce hG μ w v
  rw [adj_dist_one_1dce hadj] at ht2
  dsimp [h1dce] at hle hlt ⊢
  refine ⟨w, ?_, hadj, ?_⟩
  · dsimp [le1dce, h1dce]; omega
  · omega

private noncomputable def meet1dce {V : Type u} (G : SimpleGraph V) (μ : V)
    (hμ : hellmuthIsMedico G μ) (x y : V) : V :=
  Classical.choose (hμ x y)

private lemma meet_spec_1dce {V : Type u} {G : SimpleGraph V} {μ : V}
    (hμ : hellmuthIsMedico G μ) (x y : V) :
    hellmuthIsTripleMedian G μ x y (meet1dce G μ hμ x y) :=
  (Classical.choose_spec (hμ x y)).1

private lemma meet_unique_1dce {V : Type u} {G : SimpleGraph V} {μ : V}
    (hμ : hellmuthIsMedico G μ) {x y m : V} (hm : hellmuthIsTripleMedian G μ x y m) :
    m = meet1dce G μ hμ x y :=
  (Classical.choose_spec (hμ x y)).2 m hm

private lemma meet_le_left_1dce {V : Type u} {G : SimpleGraph V} {μ : V}
    (hμ : hellmuthIsMedico G μ) (x y : V) : le1dce G μ (meet1dce G μ hμ x y) x :=
  (meet_spec_1dce hμ x y).1

private lemma meet_le_right_1dce {V : Type u} {G : SimpleGraph V} {μ : V}
    (hμ : hellmuthIsMedico G μ) (x y : V) : le1dce G μ (meet1dce G μ hμ x y) y :=
  (meet_spec_1dce hμ x y).2.1

private lemma dist_eq_sub_meet_1dce {V : Type u} {G : SimpleGraph V} {μ : V}
    (hμ : hellmuthIsMedico G μ) (x y : V) :
    G.dist x y + 2 * h1dce G μ (meet1dce G μ hμ x y) = h1dce G μ x + h1dce G μ y := by
  obtain ⟨h1, h2, h3⟩ := meet_spec_1dce hμ x y
  rw [G.dist_comm (u := x) (v := meet1dce G μ hμ x y)] at h3
  dsimp [h1dce]
  omega

private lemma meet_comm_1dce {V : Type u} {G : SimpleGraph V} {μ : V}
    (hμ : hellmuthIsMedico G μ) (x y : V) :
    meet1dce G μ hμ x y = meet1dce G μ hμ y x := by
  apply meet_unique_1dce hμ
  obtain ⟨h1, h2, h3⟩ := meet_spec_1dce hμ x y
  refine ⟨h2, h1, ?_⟩
  rw [G.dist_comm (u := y) (v := meet1dce G μ hμ x y),
      G.dist_comm (u := meet1dce G μ hμ x y) (v := x),
      G.dist_comm (u := y) (v := x)]
  omega

private lemma meet_eq_left_of_le_1dce {V : Type u} {G : SimpleGraph V} {μ : V}
    (hμ : hellmuthIsMedico G μ) {x y : V} (hle : le1dce G μ x y) :
    meet1dce G μ hμ x y = x := by
  symm
  apply meet_unique_1dce hμ
  refine ⟨le_refl_1dce x, hle, ?_⟩
  rw [G.dist_self]
  omega

private lemma le_meet_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ : V}
    (hμ : hellmuthIsMedico G μ) :
    ∀ n : ℕ, ∀ u x y : V, h1dce G μ x + h1dce G μ y ≤ n →
      le1dce G μ u x → le1dce G μ u y → le1dce G μ u (meet1dce G μ hμ x y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u x y hsum hux huy
    by_cases heq : h1dce G μ u = h1dce G μ x
    · have hux_eq : u = x := by
        dsimp [le1dce] at hux
        exact (dist_eq_zero_iff_1dce hG).mp (by omega)
      subst hux_eq
      rw [meet_eq_left_of_le_1dce hμ huy]
      exact le_refl_1dce u
    · have hlt : h1dce G μ u < h1dce G μ x := by
        dsimp [le1dce] at hux
        omega
      obtain ⟨x', hux', hadj, hx'h⟩ := exists_lower_cover_1dce hG hux hlt
      have hsum' : h1dce G μ x' + h1dce G μ y < n := by omega
      have hum' : le1dce G μ u (meet1dce G μ hμ x' y) :=
        ih (h1dce G μ x' + h1dce G μ y) hsum' u x' y le_rfl hux' huy
      set m' := meet1dce G μ hμ x' y
      set m := meet1dce G μ hμ x y
      have hd1 : G.dist x y + 2 * h1dce G μ m = h1dce G μ x + h1dce G μ y :=
        dist_eq_sub_meet_1dce hμ x y
      have hd2 : G.dist x' y + 2 * h1dce G μ m' = h1dce G μ x' + h1dce G μ y :=
        dist_eq_sub_meet_1dce hμ x' y
      have htri1 : G.dist x y ≤ G.dist x x' + G.dist x' y := dist_triangle_1dce hG x x' y
      have htri2 : G.dist x' y ≤ G.dist x' x + G.dist x y := dist_triangle_1dce hG x' x y
      rw [adj_dist_one_1dce (adj_symm_1dce hadj)] at htri1
      rw [adj_dist_one_1dce hadj] at htri2
      have hcases : G.dist x y = G.dist x' y + 1 ∨ G.dist x y + 1 = G.dist x' y := by omega
      rcases hcases with hup | hdn
      · have hm'eq : m' = m := by
          apply meet_unique_1dce hμ
          have hm'x' : le1dce G μ m' x' := meet_le_left_1dce hμ x' y
          have hm'y : le1dce G μ m' y := meet_le_right_1dce hμ x' y
          have hx'x : le1dce G μ x' x := le_of_adj_of_lt_1dce hG hμ hadj (by omega)
          have hm'x : le1dce G μ m' x := le_trans_1dce hG hm'x' hx'x
          refine ⟨hm'x, hm'y, ?_⟩
          dsimp [le1dce, h1dce] at hm'x hm'y hd1 hd2 hx'h
          rw [G.dist_comm (u := x) (v := m')]
          omega
        rwa [← hm'eq]
      · set w := meet1dce G μ hμ x' m
        have hmx : le1dce G μ m x := meet_le_left_1dce hμ x y
        have hmy : le1dce G μ m y := meet_le_right_1dce hμ x y
        have hdx'm_le : G.dist x' m ≤ 1 + G.dist x m := by
          have := dist_triangle_1dce hG x' x m
          rw [adj_dist_one_1dce hadj] at this
          omega
        have hdx'm_ge : G.dist x m + 1 ≤ G.dist x' m := by
          have ht := dist_triangle_1dce hG x' m y
          have hm_med : G.dist x m + G.dist m y = G.dist x y := (meet_spec_1dce hμ x y).2.2
          omega
        have hdw : G.dist x' m + 2 * h1dce G μ w = h1dce G μ x' + h1dce G μ m :=
          dist_eq_sub_meet_1dce hμ x' m
        have hmx_eq : h1dce G μ m + G.dist m x = h1dce G μ x := hmx
        rw [G.dist_comm (u := m) (v := x)] at hmx_eq
        have hhw : h1dce G μ w = h1dce G μ m' := by omega
        have hwm' : w = m' := by
          apply meet_unique_1dce hμ
          have hwx' : le1dce G μ w x' := meet_le_left_1dce hμ x' m
          have hwm : le1dce G μ w m := meet_le_right_1dce hμ x' m
          have hwy : le1dce G μ w y := le_trans_1dce hG hwm hmy
          refine ⟨hwx', hwy, ?_⟩
          dsimp [le1dce, h1dce] at hwx' hwy hd2 hhw
          rw [G.dist_comm (u := x') (v := w)]
          omega
        have hm'm : le1dce G μ m' m := by
          rw [← hwm']
          exact meet_le_right_1dce hμ x' m
        exact le_trans_1dce hG hum' hm'm

private lemma exists_join_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ : V}
    (hμ : hellmuthIsMedico G μ) {a b : V} (hub : ∃ z : V, le1dce G μ a z ∧ le1dce G μ b z) :
    ∃ j : V, le1dce G μ a j ∧ le1dce G μ b j ∧
      ∀ z : V, le1dce G μ a z → le1dce G μ b z → le1dce G μ j z := by
  classical
  have hex : ∃ d : ℕ, ∃ z : V, le1dce G μ a z ∧ le1dce G μ b z ∧ h1dce G μ z = d := by
    obtain ⟨z, haz, hbz⟩ := hub
    exact ⟨h1dce G μ z, z, haz, hbz, rfl⟩
  let d := Nat.find hex
  obtain ⟨j, haj, hbj, hjd⟩ := Nat.find_spec hex
  refine ⟨j, haj, hbj, fun z haz hbz => ?_⟩
  set m := meet1dce G μ hμ j z
  have ham : le1dce G μ a m := le_meet_1dce hG hμ _ a j z le_rfl haj haz
  have hbm : le1dce G μ b m := le_meet_1dce hG hμ _ b j z le_rfl hbj hbz
  have hmj : le1dce G μ m j := meet_le_left_1dce hμ j z
  have hmz : le1dce G μ m z := meet_le_right_1dce hμ j z
  have hhm_ge : d ≤ h1dce G μ m := Nat.find_min' hex ⟨m, ham, hbm, rfl⟩
  have hhm_le : h1dce G μ m ≤ d := by
    dsimp [le1dce] at hmj
    omega
  have hm_eq_j : m = j := by
    dsimp [le1dce] at hmj
    exact (dist_eq_zero_iff_1dce hG).mp (by omega)
  rwa [← hm_eq_j]

private lemma join_height_ge_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ : V}
    (hμ : hellmuthIsMedico G μ) {a b z : V} (haz : le1dce G μ a z) (hbz : le1dce G μ b z) :
    h1dce G μ a + h1dce G μ b ≤ h1dce G μ z + h1dce G μ (meet1dce G μ hμ a b) := by
  have hd := dist_eq_sub_meet_1dce hμ a b
  have ht : G.dist a b ≤ G.dist a z + G.dist z b := dist_triangle_1dce hG a z b
  rw [G.dist_comm (u := z) (v := b)] at ht
  dsimp [le1dce] at haz hbz
  omega

private lemma mk_k23_emb_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ : V}
    (hμ : hellmuthIsMedico G μ) {t : ℕ} {w v u1 u2 u3 : V}
    (hw : h1dce G μ w = t) (hv : h1dce G μ v = t + 2)
    (hu1 : h1dce G μ u1 = t + 1) (hu2 : h1dce G μ u2 = t + 1) (hu3 : h1dce G μ u3 = t + 1)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (hw1 : G.Adj w u1) (hw2 : G.Adj w u2) (hw3 : G.Adj w u3)
    (hv1 : G.Adj v u1) (hv2 : G.Adj v u2) (hv3 : G.Adj v u3) :
    Nonempty (completeBipartiteGraph (Fin 2) (Fin 3) ↪g G) := by
  let f : Fin 2 ⊕ Fin 3 → V := fun x =>
    match x with
    | Sum.inl 0 => w
    | Sum.inl 1 => v
    | Sum.inr 0 => u1
    | Sum.inr 1 => u2
    | Sum.inr 2 => u3
  have hinj : Function.Injective f := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;> dsimp [f] at hab ⊢
    all_goals try (exfalso; have := congrArg (h1dce G μ) hab; omega)
    all_goals first
      | exact (h12 hab).elim | exact (h12 hab.symm).elim
      | exact (h13 hab).elim | exact (h13 hab.symm).elim
      | exact (h23 hab).elim | exact (h23 hab.symm).elim
  have hmap : ∀ a b : Fin 2 ⊕ Fin 3, G.Adj (f a) (f b) ↔ (completeBipartiteGraph (Fin 2) (Fin 3)).Adj a b := by
    intro a b
    have hno_wv : ¬ G.Adj w v := fun hadj => by
      have := h_diff_one_of_adj_1dce hG hμ hadj; omega
    have hno_vw : ¬ G.Adj v w := fun hadj => hno_wv (adj_symm_1dce hadj)
    have hno_same : ∀ x y : V, h1dce G μ x = t + 1 → h1dce G μ y = t + 1 → ¬ G.Adj x y :=
      fun x y hx hy hadj => h_ne_of_adj_1dce hG hμ hadj (by omega)
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a <;> fin_cases b <;> simp [f, completeBipartiteGraph, hno_wv, hno_vw]
    · fin_cases a <;> fin_cases b <;> simp [f, completeBipartiteGraph, hw1, hw2, hw3, hv1, hv2, hv3]
    · fin_cases a <;> fin_cases b <;>
        simp [f, completeBipartiteGraph, adj_symm_1dce hw1, adj_symm_1dce hw2, adj_symm_1dce hw3, adj_symm_1dce hv1, adj_symm_1dce hv2, adj_symm_1dce hv3]
    · fin_cases a <;> fin_cases b <;> simp [f, completeBipartiteGraph]
      all_goals exact hno_same _ _ (by assumption) (by assumption)
  exact ⟨⟨⟨f, hinj⟩, hmap _ _⟩⟩

private lemma cube_not_all_true (a : HellmuthDeletedCubeVertex)
    (h0 : a.val 0 = true) (h1 : a.val 1 = true) (h2 : a.val 2 = true) : False :=
  a.property (funext fun j => by fin_cases j <;> simp [h0, h1, h2])

private def cubeIdx (v : HellmuthDeletedCubeVertex) : Fin 7 :=
  match v.val 0, v.val 1, v.val 2 with
  | false, false, false => 0
  | true, false, false => 1
  | false, true, false => 2
  | false, false, true => 3
  | true, true, false => 4
  | true, false, true => 5
  | false, true, true => 6
  | true, true, true => 0

private lemma cubeIdx_inj : Function.Injective cubeIdx := by
  intro a b hab
  apply Subtype.ext
  funext i
  cases h0a : a.val 0 <;> cases h1a : a.val 1 <;> cases h2a : a.val 2 <;>
  cases h0b : b.val 0 <;> cases h1b : b.val 1 <;> cases h2b : b.val 2
  all_goals try exact (cube_not_all_true a h0a h1a h2a).elim
  all_goals try exact (cube_not_all_true b h0b h1b h2b).elim
  all_goals (dsimp [cubeIdx] at hab; simp only [h0a, h1a, h2a, h0b, h1b, h2b] at hab)
  all_goals try exact absurd hab (by decide)
  all_goals (fin_cases i <;> simp [h0a, h1a, h2a, h0b, h1b, h2b])

private lemma exists_unique_fin3 (P : Fin 3 → Prop) :
    (∃! i : Fin 3, P i) ↔
      (P 0 ∧ ¬ P 1 ∧ ¬ P 2) ∨ (¬ P 0 ∧ P 1 ∧ ¬ P 2) ∨ (¬ P 0 ∧ ¬ P 1 ∧ P 2) := by
  constructor
  · rintro ⟨i, hi, huniq⟩
    fin_cases i
    · left; exact ⟨hi, fun h1 => by have := huniq 1 h1; simp at this, fun h2 => by have := huniq 2 h2; simp at this⟩
    · right; left; exact ⟨fun h0 => by have := huniq 0 h0; simp at this, hi, fun h2 => by have := huniq 2 h2; simp at this⟩
    · right; right; exact ⟨fun h0 => by have := huniq 0 h0; simp at this, fun h1 => by have := huniq 1 h1; simp at this, hi⟩
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · exact ⟨0, h0, fun j hj => by fin_cases j <;> simp_all⟩
    · exact ⟨1, h1, fun j hj => by fin_cases j <;> simp_all⟩
    · exact ⟨2, h2, fun j hj => by fin_cases j <;> simp_all⟩

private lemma cubeAdj_iff (a b : HellmuthDeletedCubeVertex) :
    hellmuthDeletedCube.Adj a b ↔
      ((cubeIdx a = 0 ∧ (cubeIdx b = 1 ∨ cubeIdx b = 2 ∨ cubeIdx b = 3)) ∨
       (cubeIdx a = 1 ∧ (cubeIdx b = 0 ∨ cubeIdx b = 4 ∨ cubeIdx b = 5)) ∨
       (cubeIdx a = 2 ∧ (cubeIdx b = 0 ∨ cubeIdx b = 4 ∨ cubeIdx b = 6)) ∨
       (cubeIdx a = 3 ∧ (cubeIdx b = 0 ∨ cubeIdx b = 5 ∨ cubeIdx b = 6)) ∨
       (cubeIdx a = 4 ∧ (cubeIdx b = 1 ∨ cubeIdx b = 2)) ∨
       (cubeIdx a = 5 ∧ (cubeIdx b = 1 ∨ cubeIdx b = 3)) ∨
       (cubeIdx a = 6 ∧ (cubeIdx b = 2 ∨ cubeIdx b = 3))) := by
  cases h0a : a.val 0 <;> cases h1a : a.val 1 <;> cases h2a : a.val 2 <;>
  cases h0b : b.val 0 <;> cases h1b : b.val 1 <;> cases h2b : b.val 2
  all_goals try exact (cube_not_all_true a h0a h1a h2a).elim
  all_goals try exact (cube_not_all_true b h0b h1b h2b).elim
  all_goals
    dsimp [hellmuthDeletedCube, cubeIdx]
    rw [exists_unique_fin3]
    simp [h0a, h1a, h2a, h0b, h1b, h2b]

private lemma mk_q3m_emb_1dce {V : Type u} {G : SimpleGraph V}
    (v : Fin 7 → V) (hinj : Function.Injective v)
    (h01 : G.Adj (v 0) (v 1)) (h02 : G.Adj (v 0) (v 2)) (h03 : G.Adj (v 0) (v 3))
    (h14 : G.Adj (v 1) (v 4)) (h15 : G.Adj (v 1) (v 5))
    (h24 : G.Adj (v 2) (v 4)) (h26 : G.Adj (v 2) (v 6))
    (h35 : G.Adj (v 3) (v 5)) (h36 : G.Adj (v 3) (v 6))
    (hn04 : ¬ G.Adj (v 0) (v 4)) (hn05 : ¬ G.Adj (v 0) (v 5)) (hn06 : ¬ G.Adj (v 0) (v 6))
    (hn12 : ¬ G.Adj (v 1) (v 2)) (hn13 : ¬ G.Adj (v 1) (v 3)) (hn16 : ¬ G.Adj (v 1) (v 6))
    (hn23 : ¬ G.Adj (v 2) (v 3)) (hn25 : ¬ G.Adj (v 2) (v 5))
    (hn34 : ¬ G.Adj (v 3) (v 4))
    (hn45 : ¬ G.Adj (v 4) (v 5)) (hn46 : ¬ G.Adj (v 4) (v 6)) (hn56 : ¬ G.Adj (v 5) (v 6)) :
    Nonempty (hellmuthDeletedCube ↪g G) := by
  have hdiag : ∀ k : Fin 7, ¬ G.Adj (v k) (v k) := fun k => G.loopless.irrefl (v k)
  have hmap : ∀ i j : Fin 7, G.Adj (v i) (v j) ↔
      ((i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
       (i = 1 ∧ (j = 0 ∨ j = 4 ∨ j = 5)) ∨
       (i = 2 ∧ (j = 0 ∨ j = 4 ∨ j = 6)) ∨
       (i = 3 ∧ (j = 0 ∨ j = 5 ∨ j = 6)) ∨
       (i = 4 ∧ (j = 1 ∨ j = 2)) ∨
       (i = 5 ∧ (j = 1 ∨ j = 3)) ∨
       (i = 6 ∧ (j = 2 ∨ j = 3))) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp
    all_goals first
      | exact hdiag _
      | exact h01 | exact h02 | exact h03 | exact h14 | exact h15
      | exact h24 | exact h26 | exact h35 | exact h36
      | exact adj_symm_1dce h01 | exact adj_symm_1dce h02 | exact adj_symm_1dce h03
      | exact adj_symm_1dce h14 | exact adj_symm_1dce h15 | exact adj_symm_1dce h24
      | exact adj_symm_1dce h26 | exact adj_symm_1dce h35 | exact adj_symm_1dce h36
      | exact hn04 | exact hn05 | exact hn06 | exact hn12 | exact hn13 | exact hn16
      | exact hn23 | exact hn25 | exact hn34 | exact hn45 | exact hn46 | exact hn56
      | exact fun h => hn04 (adj_symm_1dce h) | exact fun h => hn05 (adj_symm_1dce h)
      | exact fun h => hn06 (adj_symm_1dce h) | exact fun h => hn12 (adj_symm_1dce h)
      | exact fun h => hn13 (adj_symm_1dce h) | exact fun h => hn16 (adj_symm_1dce h)
      | exact fun h => hn23 (adj_symm_1dce h) | exact fun h => hn25 (adj_symm_1dce h)
      | exact fun h => hn34 (adj_symm_1dce h) | exact fun h => hn45 (adj_symm_1dce h)
      | exact fun h => hn46 (adj_symm_1dce h) | exact fun h => hn56 (adj_symm_1dce h)
  exact ⟨⟨⟨fun x => v (cubeIdx x), hinj.comp cubeIdx_inj⟩,
    fun {a b} => (hmap (cubeIdx a) (cubeIdx b)).trans (cubeAdj_iff a b).symm⟩⟩

private lemma height_join_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ : V}
    (hμ : hellmuthIsMedico G μ) (hnoQ3 : ¬ Nonempty (hellmuthDeletedCube ↪g G)) :
    ∀ d : ℕ, ∀ a b j : V,
      le1dce G μ a j → le1dce G μ b j →
      (∀ z : V, le1dce G μ a z → le1dce G μ b z → le1dce G μ j z) →
      h1dce G μ j - h1dce G μ (meet1dce G μ hμ a b) ≤ d →
      h1dce G μ j + h1dce G μ (meet1dce G μ hμ a b) = h1dce G μ a + h1dce G μ b := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b j haj hbj hjlub hdiff
    have hge := join_height_ge_1dce hG hμ haj hbj
    by_contra hne
    have hgt : h1dce G μ a + h1dce G μ b < h1dce G μ j + h1dce G μ (meet1dce G μ hμ a b) := by
      omega
    have ha_lt : h1dce G μ a < h1dce G μ j := by
      have hmle := meet_le_right_1dce hμ a b
      dsimp [le1dce] at haj hmle; omega
    have hb_lt : h1dce G μ b < h1dce G μ j := by
      have hmle := meet_le_left_1dce hμ a b
      dsimp [le1dce] at hbj hmle; omega
    obtain ⟨z1, haz1, hz1j, hz1h⟩ := exists_lower_cover_1dce hG haj ha_lt
    obtain ⟨z2, hbz2, hz2j, hz2h⟩ := exists_lower_cover_1dce hG hbj hb_lt
    have hz1_le : le1dce G μ z1 j := le_of_adj_of_lt_1dce hG hμ hz1j (by omega)
    have hz2_le : le1dce G μ z2 j := le_of_adj_of_lt_1dce hG hμ hz2j (by omega)
    have hz1_ne_z2 : z1 ≠ z2 := by
      intro heq
      subst heq
      have hjz1 := hjlub z1 haz1 hbz2
      dsimp [le1dce] at hjz1; omega
    set m := meet1dce G μ hμ z1 z2
    have hdz1z2 : G.dist z1 z2 = 2 := by
      have hle2 : G.dist z1 z2 ≤ 2 := by
        have := dist_triangle_1dce hG z1 j z2
        rw [adj_dist_one_1dce hz1j, adj_dist_one_1dce (adj_symm_1dce hz2j)] at this; omega
      have hne0 : G.dist z1 z2 ≠ 0 := fun h0 => hz1_ne_z2 ((dist_eq_zero_iff_1dce hG).mp h0)
      have hne1 : G.dist z1 z2 ≠ 1 := fun h1 =>
        h_ne_of_adj_1dce hG hμ (G.dist_eq_one_iff_adj.mp h1) (by omega)
      omega
    have hmh : h1dce G μ m + 2 = h1dce G μ j := by
      have : G.dist z1 z2 + 2 * h1dce G μ m = h1dce G μ z1 + h1dce G μ z2 :=
        dist_eq_sub_meet_1dce hμ z1 z2
      omega
    have hma_le : h1dce G μ (meet1dce G μ hμ a b) ≤ h1dce G μ a := by
      have := meet_le_left_1dce hμ a b; dsimp [le1dce] at this; omega
    have hmb_le : h1dce G μ (meet1dce G μ hμ a b) ≤ h1dce G μ b := by
      have := meet_le_right_1dce hμ a b; dsimp [le1dce] at this; omega
    have hmj_le : h1dce G μ (meet1dce G μ hμ a b) ≤ h1dce G μ j := by
      have := le_trans_1dce hG (meet_le_left_1dce hμ a b) haj
      dsimp [le1dce] at this; omega
    have hm_le_z1 : le1dce G μ m z1 := meet_le_left_1dce hμ z1 z2
    have hm_le_z2 : le1dce G μ m z2 := meet_le_right_1dce hμ z1 z2
    have hab_le_m : le1dce G μ (meet1dce G μ hμ a b) m :=
      le_meet_1dce hG hμ _ _ z1 z2 le_rfl
        (le_trans_1dce hG (meet_le_left_1dce hμ a b) haz1)
        (le_trans_1dce hG (meet_le_right_1dce hμ a b) hbz2)
    obtain ⟨jam, hajam, hmjam, hjamlub⟩ := exists_join_1dce hG hμ ⟨z1, haz1, hm_le_z1⟩
    have hjam_le_z1 : le1dce G μ jam z1 := hjamlub z1 haz1 hm_le_z1
    have hjam_eq_z1 : jam = z1 := by
      have h1 : h1dce G μ m ≤ h1dce G μ jam := by dsimp [le1dce] at hmjam; omega
      have h2 : h1dce G μ jam ≤ h1dce G μ z1 := by dsimp [le1dce] at hjam_le_z1; omega
      by_cases hmj : h1dce G μ jam = h1dce G μ m
      · exfalso
        have hjeq : jam = m := by
          dsimp [le1dce] at hmjam
          exact ((dist_eq_zero_iff_1dce hG).mp (by omega)).symm
        rw [hjeq] at hajam
        have hjz2 := hjlub z2 (le_trans_1dce hG hajam hm_le_z2) hbz2
        dsimp [le1dce] at hjz2; omega
      · dsimp [le1dce] at hjam_le_z1
        exact (dist_eq_zero_iff_1dce hG).mp (by omega)
    subst jam
    have hab_le_am : le1dce G μ (meet1dce G μ hμ a b) (meet1dce G μ hμ a m) :=
      le_meet_1dce hG hμ _ _ a m le_rfl (meet_le_left_1dce hμ a b) hab_le_m
    have hih_am : h1dce G μ z1 + h1dce G μ (meet1dce G μ hμ a m) = h1dce G μ a + h1dce G μ m := by
      apply ih (h1dce G μ z1 - h1dce G μ (meet1dce G μ hμ a m)) _ a m z1 haz1 hm_le_z1 hjamlub le_rfl
      dsimp [le1dce] at hab_le_am; omega
    obtain ⟨jbm, hbjbm, hmjbm, hjbmlub⟩ := exists_join_1dce hG hμ ⟨z2, hbz2, hm_le_z2⟩
    have hjbm_le_z2 : le1dce G μ jbm z2 := hjbmlub z2 hbz2 hm_le_z2
    have hjbm_eq_z2 : jbm = z2 := by
      have h1 : h1dce G μ m ≤ h1dce G μ jbm := by dsimp [le1dce] at hmjbm; omega
      have h2 : h1dce G μ jbm ≤ h1dce G μ z2 := by dsimp [le1dce] at hjbm_le_z2; omega
      by_cases hmj : h1dce G μ jbm = h1dce G μ m
      · exfalso
        have hjeq : jbm = m := by
          dsimp [le1dce] at hmjbm
          exact ((dist_eq_zero_iff_1dce hG).mp (by omega)).symm
        rw [hjeq] at hbjbm
        have hjz1 := hjlub z1 haz1 (le_trans_1dce hG hbjbm hm_le_z1)
        dsimp [le1dce] at hjz1; omega
      · dsimp [le1dce] at hjbm_le_z2
        exact (dist_eq_zero_iff_1dce hG).mp (by omega)
    subst jbm
    have hab_le_bm : le1dce G μ (meet1dce G μ hμ a b) (meet1dce G μ hμ b m) :=
      le_meet_1dce hG hμ _ _ b m le_rfl (meet_le_right_1dce hμ a b) hab_le_m
    have hih_bm : h1dce G μ z2 + h1dce G μ (meet1dce G μ hμ b m) = h1dce G μ b + h1dce G μ m := by
      apply ih (h1dce G μ z2 - h1dce G μ (meet1dce G μ hμ b m)) _ b m z2 hbz2 hm_le_z2 hjbmlub le_rfl
      dsimp [le1dce] at hab_le_bm; omega
    set a' := meet1dce G μ hμ a m
    set b' := meet1dce G μ hμ b m
    change h1dce G μ z1 + h1dce G μ a' = h1dce G μ a + h1dce G μ m at hih_am
    change h1dce G μ z2 + h1dce G μ b' = h1dce G μ b + h1dce G μ m at hih_bm
    have ha'b'_eq : meet1dce G μ hμ a' b' = meet1dce G μ hμ a b := by
      apply le_antisymm_1dce hG
      · exact le_meet_1dce hG hμ _ _ a b le_rfl
          (le_trans_1dce hG (meet_le_left_1dce hμ a' b') (meet_le_left_1dce hμ a m))
          (le_trans_1dce hG (meet_le_right_1dce hμ a' b') (meet_le_left_1dce hμ b m))
      · exact le_meet_1dce hG hμ _ _ a' b' le_rfl hab_le_am hab_le_bm
    obtain ⟨c, ha'c, hb'c, hclub⟩ := exists_join_1dce hG hμ ⟨m, meet_le_right_1dce hμ a m, meet_le_right_1dce hμ b m⟩
    have hcm : le1dce G μ c m := hclub m (meet_le_right_1dce hμ a m) (meet_le_right_1dce hμ b m)
    have hih_c : h1dce G μ c + h1dce G μ (meet1dce G μ hμ a' b') = h1dce G μ a' + h1dce G μ b' := by
      apply ih (h1dce G μ c - h1dce G μ (meet1dce G μ hμ a' b')) _ a' b' c ha'c hb'c hclub le_rfl
      rw [ha'b'_eq]
      dsimp [le1dce] at hcm; omega
    rw [ha'b'_eq] at hih_c
    have hch_lt_m : h1dce G μ c < h1dce G μ m := by
      have : h1dce G μ c ≤ h1dce G μ m := by dsimp [le1dce] at hcm; omega
      omega
    obtain ⟨c1, hac1, hcc1, hc1lub⟩ := exists_join_1dce hG hμ ⟨z1, haz1, le_trans_1dce hG hcm hm_le_z1⟩
    have hc1z1 : le1dce G μ c1 z1 := hc1lub z1 haz1 (le_trans_1dce hG hcm hm_le_z1)
    have ham_ac : meet1dce G μ hμ a c = a' := by
      apply le_antisymm_1dce hG
      · exact le_meet_1dce hG hμ _ _ a m le_rfl (meet_le_left_1dce hμ a c)
          (le_trans_1dce hG (meet_le_right_1dce hμ a c) hcm)
      · exact le_meet_1dce hG hμ _ _ a c le_rfl (meet_le_left_1dce hμ a m) ha'c
    have hih_c1 : h1dce G μ c1 + h1dce G μ (meet1dce G μ hμ a c) = h1dce G μ a + h1dce G μ c := by
      apply ih (h1dce G μ c1 - h1dce G μ (meet1dce G μ hμ a c)) _ a c c1 hac1 hcc1 hc1lub le_rfl
      rw [ham_ac]
      dsimp [le1dce] at hc1z1 hab_le_am; omega
    rw [ham_ac] at hih_c1
    have hc1h : h1dce G μ c1 = h1dce G μ c + 1 := by omega
    obtain ⟨c2, hbc2, hcc2, hc2lub⟩ := exists_join_1dce hG hμ ⟨z2, hbz2, le_trans_1dce hG hcm hm_le_z2⟩
    have hc2z2 : le1dce G μ c2 z2 := hc2lub z2 hbz2 (le_trans_1dce hG hcm hm_le_z2)
    have hbm_bc : meet1dce G μ hμ b c = b' := by
      apply le_antisymm_1dce hG
      · exact le_meet_1dce hG hμ _ _ b m le_rfl (meet_le_left_1dce hμ b c)
          (le_trans_1dce hG (meet_le_right_1dce hμ b c) hcm)
      · exact le_meet_1dce hG hμ _ _ b c le_rfl (meet_le_left_1dce hμ b m) hb'c
    have hih_c2 : h1dce G μ c2 + h1dce G μ (meet1dce G μ hμ b c) = h1dce G μ b + h1dce G μ c := by
      apply ih (h1dce G μ c2 - h1dce G μ (meet1dce G μ hμ b c)) _ b c c2 hbc2 hcc2 hc2lub le_rfl
      rw [hbm_bc]
      dsimp [le1dce] at hc2z2 hab_le_bm; omega
    rw [hbm_bc] at hih_c2
    have hc2h : h1dce G μ c2 = h1dce G μ c + 1 := by omega
    obtain ⟨c3, hcc3_adj, hc3m, hc3h⟩ := exists_upper_cover_1dce hG hcm hch_lt_m
    have hcc3 : le1dce G μ c c3 := le_of_adj_of_lt_1dce hG hμ hcc3_adj (by omega)
    obtain ⟨d13, hc1d13, hc3d13, hd13lub⟩ := exists_join_1dce hG hμ ⟨z1, hc1z1, le_trans_1dce hG hc3m hm_le_z1⟩
    have hd13z1 : le1dce G μ d13 z1 := hd13lub z1 hc1z1 (le_trans_1dce hG hc3m hm_le_z1)
    have hc1_ne_c3 : c1 ≠ c3 := by
      intro heq
      rw [heq] at hac1
      have hjz2 := hjlub z2 (le_trans_1dce hG (le_trans_1dce hG hac1 hc3m) hm_le_z2) hbz2
      dsimp [le1dce] at hjz2; omega
    have hc1c3_meet : meet1dce G μ hμ c1 c3 = c := by
      have hcle := le_meet_1dce hG hμ _ _ c1 c3 le_rfl hcc1 hcc3
      have hle1 := meet_le_left_1dce hμ c1 c3
      have hle3 := meet_le_right_1dce hμ c1 c3
      by_cases heqh : h1dce G μ (meet1dce G μ hμ c1 c3) = h1dce G μ c
      · dsimp [le1dce] at hcle
        exact ((dist_eq_zero_iff_1dce hG).mp (by omega)).symm
      · exfalso
        have h1 : meet1dce G μ hμ c1 c3 = c1 := by
          dsimp [le1dce] at hcle hle1
          exact (dist_eq_zero_iff_1dce hG).mp (by omega)
        have h3 : meet1dce G μ hμ c1 c3 = c3 := by
          dsimp [le1dce] at hcle hle3
          exact (dist_eq_zero_iff_1dce hG).mp (by omega)
        exact hc1_ne_c3 (h1.symm.trans h3)
    have hih_d13 : h1dce G μ d13 + h1dce G μ (meet1dce G μ hμ c1 c3) = h1dce G μ c1 + h1dce G μ c3 := by
      apply ih (h1dce G μ d13 - h1dce G μ (meet1dce G μ hμ c1 c3)) _ c1 c3 d13 hc1d13 hc3d13 hd13lub le_rfl
      rw [hc1c3_meet]
      have hab_le_c : le1dce G μ (meet1dce G μ hμ a b) c := le_trans_1dce hG hab_le_am ha'c
      dsimp [le1dce] at hd13z1 hab_le_c; omega
    rw [hc1c3_meet] at hih_d13
    have hd13h : h1dce G μ d13 = h1dce G μ c + 2 := by omega
    obtain ⟨d23, hc2d23, hc3d23, hd23lub⟩ := exists_join_1dce hG hμ ⟨z2, hc2z2, le_trans_1dce hG hc3m hm_le_z2⟩
    have hd23z2 : le1dce G μ d23 z2 := hd23lub z2 hc2z2 (le_trans_1dce hG hc3m hm_le_z2)
    have hc2_ne_c3 : c2 ≠ c3 := by
      intro heq
      rw [heq] at hbc2
      have hjz1 := hjlub z1 haz1 (le_trans_1dce hG (le_trans_1dce hG hbc2 hc3m) hm_le_z1)
      dsimp [le1dce] at hjz1; omega
    have hc2c3_meet : meet1dce G μ hμ c2 c3 = c := by
      have hcle := le_meet_1dce hG hμ _ _ c2 c3 le_rfl hcc2 hcc3
      have hle2 := meet_le_left_1dce hμ c2 c3
      have hle3 := meet_le_right_1dce hμ c2 c3
      by_cases heqh : h1dce G μ (meet1dce G μ hμ c2 c3) = h1dce G μ c
      · dsimp [le1dce] at hcle
        exact ((dist_eq_zero_iff_1dce hG).mp (by omega)).symm
      · exfalso
        have h2 : meet1dce G μ hμ c2 c3 = c2 := by
          dsimp [le1dce] at hcle hle2
          exact (dist_eq_zero_iff_1dce hG).mp (by omega)
        have h3 : meet1dce G μ hμ c2 c3 = c3 := by
          dsimp [le1dce] at hcle hle3
          exact (dist_eq_zero_iff_1dce hG).mp (by omega)
        exact hc2_ne_c3 (h2.symm.trans h3)
    have hih_d23 : h1dce G μ d23 + h1dce G μ (meet1dce G μ hμ c2 c3) = h1dce G μ c2 + h1dce G μ c3 := by
      apply ih (h1dce G μ d23 - h1dce G μ (meet1dce G μ hμ c2 c3)) _ c2 c3 d23 hc2d23 hc3d23 hd23lub le_rfl
      rw [hc2c3_meet]
      have hab_le_c : le1dce G μ (meet1dce G μ hμ a b) c := le_trans_1dce hG hab_le_am ha'c
      dsimp [le1dce] at hd23z2 hab_le_c; omega
    rw [hc2c3_meet] at hih_d23
    have hd23h : h1dce G μ d23 = h1dce G μ c + 2 := by omega
    have hd13j : le1dce G μ d13 j := le_trans_1dce hG hd13z1 hz1_le
    have hd23j : le1dce G μ d23 j := le_trans_1dce hG hd23z2 hz2_le
    have hd1323_lub : ∀ z : V, le1dce G μ d13 z → le1dce G μ d23 z → le1dce G μ j z :=
      fun z h1 h2 => hjlub z (le_trans_1dce hG (le_trans_1dce hG hac1 hc1d13) h1) (le_trans_1dce hG (le_trans_1dce hG hbc2 hc2d23) h2)
    have hc3_le_dmeet : le1dce G μ c3 (meet1dce G μ hμ d13 d23) :=
      le_meet_1dce hG hμ _ _ d13 d23 le_rfl hc3d13 hc3d23
    have hd13_ne_d23 : d13 ≠ d23 := by
      intro heq
      rw [heq] at hc1d13
      have hjz2 := hjlub z2 (le_trans_1dce hG (le_trans_1dce hG hac1 hc1d13) hd23z2) hbz2
      dsimp [le1dce] at hjz2; omega
    have hdmeet_eq_c3 : meet1dce G μ hμ d13 d23 = c3 := by
      have hle1 := meet_le_left_1dce hμ d13 d23
      have hle2 := meet_le_right_1dce hμ d13 d23
      by_cases heqh : h1dce G μ (meet1dce G μ hμ d13 d23) = h1dce G μ c3
      · dsimp [le1dce] at hc3_le_dmeet
        exact ((dist_eq_zero_iff_1dce hG).mp (by omega)).symm
      · exfalso
        have h1 : meet1dce G μ hμ d13 d23 = d13 := by
          dsimp [le1dce] at hc3_le_dmeet hle1
          exact (dist_eq_zero_iff_1dce hG).mp (by omega)
        have h2 : meet1dce G μ hμ d13 d23 = d23 := by
          dsimp [le1dce] at hc3_le_dmeet hle2
          exact (dist_eq_zero_iff_1dce hG).mp (by omega)
        exact hd13_ne_d23 (h1.symm.trans h2)
    have hih_j : h1dce G μ j + h1dce G μ (meet1dce G μ hμ d13 d23) = h1dce G μ d13 + h1dce G μ d23 := by
      apply ih (h1dce G μ j - h1dce G μ (meet1dce G μ hμ d13 d23)) _ d13 d23 j hd13j hd23j hd1323_lub le_rfl
      rw [hdmeet_eq_c3]
      have hab_le_c : le1dce G μ (meet1dce G μ hμ a b) c := le_trans_1dce hG hab_le_am ha'c
      dsimp [le1dce] at hab_le_c; omega
    rw [hdmeet_eq_c3] at hih_j
    have hjh : h1dce G μ j = h1dce G μ c + 3 := by omega
    have hd13_eq_z1 : d13 = z1 := by
      dsimp [le1dce] at hd13z1; exact (dist_eq_zero_iff_1dce hG).mp (by omega)
    have hd23_eq_z2 : d23 = z2 := by
      dsimp [le1dce] at hd23z2; exact (dist_eq_zero_iff_1dce hG).mp (by omega)
    have hc3_eq_m : c3 = m := by
      dsimp [le1dce] at hc3m; exact (dist_eq_zero_iff_1dce hG).mp (by omega)
    subst d13; subst d23; subst c3
    have hc1_ne_c2 : c1 ≠ c2 := by
      intro heq
      rw [heq] at hac1
      have hjz2 := hjlub z2 (le_trans_1dce hG hac1 hc2z2) hbz2
      dsimp [le1dce] at hjz2; omega
    have hno_c2_z1 : ¬ G.Adj c2 z1 := fun hadj => by
      have hle := le_of_adj_of_lt_1dce hG hμ hadj (by omega)
      have hjz1 := hjlub z1 haz1 (le_trans_1dce hG hbc2 hle)
      dsimp [le1dce] at hjz1; omega
    have hno_c1_z2 : ¬ G.Adj c1 z2 := fun hadj => by
      have hle := le_of_adj_of_lt_1dce hG hμ hadj (by omega)
      have hjz2 := hjlub z2 (le_trans_1dce hG hac1 hle) hbz2
      dsimp [le1dce] at hjz2; omega
    have hno_diff : ∀ x y : V, (h1dce G μ x + 1 ≠ h1dce G μ y ∧ h1dce G μ y + 1 ≠ h1dce G μ x) → ¬ G.Adj x y :=
      fun x y hne hadj => by have := h_diff_one_of_adj_1dce hG hμ hadj; omega
    let vv : Fin 7 → V := fun i => match i with | 0 => m | 1 => c | 2 => z1 | 3 => z2 | 4 => c1 | 5 => c2 | 6 => j
    have hvinj : Function.Injective vv := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> dsimp [vv] at hpq ⊢
      all_goals try rfl
      all_goals try (exfalso; have := congrArg (h1dce G μ) hpq; omega)
      · exact (hc1_ne_c3 hpq.symm).elim
      · exact (hc2_ne_c3 hpq.symm).elim
      · exact (hz1_ne_z2 hpq).elim
      · exact (hz1_ne_z2 hpq.symm).elim
      · exact (hc1_ne_c3 hpq).elim
      · exact (hc1_ne_c2 hpq).elim
      · exact (hc2_ne_c3 hpq).elim
      · exact (hc1_ne_c2 hpq.symm).elim
    exact hnoQ3 (mk_q3m_emb_1dce vv hvinj
      (adj_symm_1dce hcc3_adj)
      (adj_of_le_of_succ_1dce hm_le_z1 (by dsimp [vv]; omega))
      (adj_of_le_of_succ_1dce hm_le_z2 (by dsimp [vv]; omega))
      (adj_of_le_of_succ_1dce hcc1 (by dsimp [vv]; omega))
      (adj_of_le_of_succ_1dce hcc2 (by dsimp [vv]; omega))
      (adj_symm_1dce (adj_of_le_of_succ_1dce hc1z1 (by dsimp [vv]; omega)))
      hz1j
      (adj_symm_1dce (adj_of_le_of_succ_1dce hc2z2 (by dsimp [vv]; omega)))
      hz2j
      (hno_diff _ _ (by dsimp [vv]; omega))
      (hno_diff _ _ (by dsimp [vv]; omega))
      (hno_diff _ _ (by dsimp [vv]; omega))
      (hno_diff _ _ (by dsimp [vv]; omega))
      (hno_diff _ _ (by dsimp [vv]; omega))
      (hno_diff _ _ (by dsimp [vv]; omega))
      (hno_diff _ _ (by dsimp [vv]; omega))
      (fun h => hno_c2_z1 (adj_symm_1dce h))
      (fun h => hno_c1_z2 (adj_symm_1dce h))
      (hno_diff _ _ (by dsimp [vv]; omega))
      (hno_diff _ _ (by dsimp [vv]; omega))
      (hno_diff _ _ (by dsimp [vv]; omega)))

private lemma no_three_upper_covers_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ : V}
    (hμ : hellmuthIsMedico G μ)
    (hnoQ3 : ¬ Nonempty (hellmuthDeletedCube ↪g G))
    (hnoK23 : ¬ Nonempty (completeBipartiteGraph (Fin 2) (Fin 3) ↪g G))
    {w u1 u2 u3 : V}
    (hw1 : G.Adj w u1) (hw2 : G.Adj w u2) (hw3 : G.Adj w u3)
    (hu1 : h1dce G μ u1 = h1dce G μ w + 1)
    (hu2 : h1dce G μ u2 = h1dce G μ w + 1)
    (hu3 : h1dce G μ u3 = h1dce G μ w + 1)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (hub12 : ∃ z, le1dce G μ u1 z ∧ le1dce G μ u2 z)
    (hub13 : ∃ z, le1dce G μ u1 z ∧ le1dce G μ u3 z)
    (hub23 : ∃ z, le1dce G μ u2 z ∧ le1dce G μ u3 z) : False := by
  have hle1 : le1dce G μ w u1 := le_of_adj_of_lt_1dce hG hμ hw1 (by omega)
  have hle2 : le1dce G μ w u2 := le_of_adj_of_lt_1dce hG hμ hw2 (by omega)
  have hle3 : le1dce G μ w u3 := le_of_adj_of_lt_1dce hG hμ hw3 (by omega)
  have hmeet_pair : ∀ x y : V, le1dce G μ w x → le1dce G μ w y →
      h1dce G μ x = h1dce G μ w + 1 → h1dce G μ y = h1dce G μ w + 1 → x ≠ y →
      meet1dce G μ hμ x y = w := by
    intro x y hwx hwy hx hy hxy
    have hwle := le_meet_1dce hG hμ _ w x y le_rfl hwx hwy
    have hlex := meet_le_left_1dce hμ x y
    have hley := meet_le_right_1dce hμ x y
    by_cases heq : h1dce G μ (meet1dce G μ hμ x y) = h1dce G μ w
    · dsimp [le1dce] at hwle
      exact ((dist_eq_zero_iff_1dce hG).mp (by omega)).symm
    · exfalso
      have h1 : meet1dce G μ hμ x y = x := by
        dsimp [le1dce] at hwle hlex
        exact (dist_eq_zero_iff_1dce hG).mp (by omega)
      have h2 : meet1dce G μ hμ x y = y := by
        dsimp [le1dce] at hwle hley
        exact (dist_eq_zero_iff_1dce hG).mp (by omega)
      exact hxy (h1.symm.trans h2)
  obtain ⟨v12, h1_12, h2_12, hlub12⟩ := exists_join_1dce hG hμ hub12
  obtain ⟨v13, h1_13, h3_13, hlub13⟩ := exists_join_1dce hG hμ hub13
  obtain ⟨v23, h2_23, h3_23, hlub23⟩ := exists_join_1dce hG hμ hub23
  have hv12h : h1dce G μ v12 = h1dce G μ w + 2 := by
    have := height_join_1dce hG hμ hnoQ3 _ u1 u2 v12 h1_12 h2_12 hlub12 le_rfl
    rw [hmeet_pair u1 u2 hle1 hle2 hu1 hu2 h12] at this; omega
  have hv13h : h1dce G μ v13 = h1dce G μ w + 2 := by
    have := height_join_1dce hG hμ hnoQ3 _ u1 u3 v13 h1_13 h3_13 hlub13 le_rfl
    rw [hmeet_pair u1 u3 hle1 hle3 hu1 hu3 h13] at this; omega
  have hv23h : h1dce G μ v23 = h1dce G μ w + 2 := by
    have := height_join_1dce hG hμ hnoQ3 _ u2 u3 v23 h2_23 h3_23 hlub23 le_rfl
    rw [hmeet_pair u2 u3 hle2 hle3 hu2 hu3 h23] at this; omega
  have hadj1_12 : G.Adj u1 v12 := adj_of_le_of_succ_1dce h1_12 (by omega)
  have hadj2_12 : G.Adj u2 v12 := adj_of_le_of_succ_1dce h2_12 (by omega)
  have hadj1_13 : G.Adj u1 v13 := adj_of_le_of_succ_1dce h1_13 (by omega)
  have hadj3_13 : G.Adj u3 v13 := adj_of_le_of_succ_1dce h3_13 (by omega)
  have hadj2_23 : G.Adj u2 v23 := adj_of_le_of_succ_1dce h2_23 (by omega)
  have hadj3_23 : G.Adj u3 v23 := adj_of_le_of_succ_1dce h3_23 (by omega)
  by_cases heq1213 : v12 = v13
  · subst heq1213
    exact hnoK23 (mk_k23_emb_1dce hG hμ rfl hv12h hu1 hu2 hu3 h12 h13 h23
      hw1 hw2 hw3 (adj_symm_1dce hadj1_12) (adj_symm_1dce hadj2_12) (adj_symm_1dce hadj3_13))
  by_cases heq1223 : v12 = v23
  · subst heq1223
    exact hnoK23 (mk_k23_emb_1dce hG hμ rfl hv12h hu1 hu2 hu3 h12 h13 h23
      hw1 hw2 hw3 (adj_symm_1dce hadj1_12) (adj_symm_1dce hadj2_12) (adj_symm_1dce hadj3_23))
  by_cases heq1323 : v13 = v23
  · subst heq1323
    exact hnoK23 (mk_k23_emb_1dce hG hμ rfl hv13h hu1 hu2 hu3 h12 h13 h23
      hw1 hw2 hw3 (adj_symm_1dce hadj1_13) (adj_symm_1dce hadj2_23) (adj_symm_1dce hadj3_13))
  have hno_u3_v12 : ¬ G.Adj u3 v12 := fun hadj => by
    have hle := le_of_adj_of_lt_1dce hG hμ hadj (by omega)
    have h13le := hlub13 v12 h1_12 hle
    dsimp [le1dce] at h13le
    exact heq1213 ((dist_eq_zero_iff_1dce hG).mp (by omega)).symm
  have hno_u2_v13 : ¬ G.Adj u2 v13 := fun hadj => by
    have hle := le_of_adj_of_lt_1dce hG hμ hadj (by omega)
    have h12le := hlub12 v13 h1_13 hle
    dsimp [le1dce] at h12le
    exact heq1213 ((dist_eq_zero_iff_1dce hG).mp (by omega))
  have hno_u1_v23 : ¬ G.Adj u1 v23 := fun hadj => by
    have hle := le_of_adj_of_lt_1dce hG hμ hadj (by omega)
    have h12le := hlub12 v23 hle h2_23
    dsimp [le1dce] at h12le
    exact heq1223 ((dist_eq_zero_iff_1dce hG).mp (by omega))
  have hno_diff : ∀ x y : V, (h1dce G μ x + 1 ≠ h1dce G μ y ∧ h1dce G μ y + 1 ≠ h1dce G μ x) → ¬ G.Adj x y :=
    fun x y hne hadj => by have := h_diff_one_of_adj_1dce hG hμ hadj; omega
  let vv : Fin 7 → V := fun i => match i with | 0 => w | 1 => u1 | 2 => u2 | 3 => u3 | 4 => v12 | 5 => v13 | 6 => v23
  have hvinj : Function.Injective vv := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> dsimp [vv] at hpq ⊢
    all_goals try rfl
    all_goals try (exfalso; have := congrArg (h1dce G μ) hpq; omega)
    · exact (h12 hpq).elim
    · exact (h13 hpq).elim
    · exact (h12 hpq.symm).elim
    · exact (h23 hpq).elim
    · exact (h13 hpq.symm).elim
    · exact (h23 hpq.symm).elim
    · exact (heq1213 hpq).elim
    · exact (heq1223 hpq).elim
    · exact (heq1213 hpq.symm).elim
    · exact (heq1323 hpq).elim
    · exact (heq1223 hpq.symm).elim
    · exact (heq1323 hpq.symm).elim
  exact hnoQ3 (mk_q3m_emb_1dce vv hvinj
    hw1 hw2 hw3
    hadj1_12 hadj1_13
    hadj2_12 hadj2_23
    hadj3_13 hadj3_23
    (hno_diff _ _ (by dsimp [vv]; omega))
    (hno_diff _ _ (by dsimp [vv]; omega))
    (hno_diff _ _ (by dsimp [vv]; omega))
    (hno_diff _ _ (by dsimp [vv]; omega))
    (hno_diff _ _ (by dsimp [vv]; omega))
    hno_u1_v23
    (hno_diff _ _ (by dsimp [vv]; omega))
    hno_u2_v13
    hno_u3_v12
    (hno_diff _ _ (by dsimp [vv]; omega))
    (hno_diff _ _ (by dsimp [vv]; omega))
    (hno_diff _ _ (by dsimp [vv]; omega)))

private lemma unique_median_of_c_eq_w_1dce {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {μ : V}
    (hμ : hellmuthIsMedico G μ)
    (hnoQ3 : ¬ Nonempty (hellmuthDeletedCube ↪g G))
    (hnoK23 : ¬ Nonempty (completeBipartiteGraph (Fin 2) (Fin 3) ↪g G))
    (x y z : V)
    (hcw : meet1dce G μ hμ x z = meet1dce G μ hμ (meet1dce G μ hμ x y) (meet1dce G μ hμ y z)) :
    ∃! m : V, hellmuthIsTripleMedian G x y z m := by
  set a := meet1dce G μ hμ x y
  set b := meet1dce G μ hμ y z
  set w := meet1dce G μ hμ a b
  have hax : le1dce G μ a x := meet_le_left_1dce hμ x y
  have hay : le1dce G μ a y := meet_le_right_1dce hμ x y
  have hby : le1dce G μ b y := meet_le_left_1dce hμ y z
  have hbz : le1dce G μ b z := meet_le_right_1dce hμ y z
  have hwa : le1dce G μ w a := meet_le_left_1dce hμ a b
  have hwb : le1dce G μ w b := meet_le_right_1dce hμ a b
  obtain ⟨m, ham, hbm, hmlub⟩ := exists_join_1dce hG hμ ⟨y, hay, hby⟩
  have hmy : le1dce G μ m y := hmlub y hay hby
  have hmh : h1dce G μ m + h1dce G μ w = h1dce G μ a + h1dce G μ b :=
    height_join_1dce hG hμ hnoQ3 _ a b m ham hbm hmlub le_rfl
  have hmx_eq : meet1dce G μ hμ m x = a := by
    apply le_antisymm_1dce hG
    · exact le_meet_1dce hG hμ _ _ x y le_rfl (meet_le_right_1dce hμ m x)
        (le_trans_1dce hG (meet_le_left_1dce hμ m x) hmy)
    · exact le_meet_1dce hG hμ _ _ m x le_rfl ham hax
  have hmz_eq : meet1dce G μ hμ m z = b := by
    apply le_antisymm_1dce hG
    · exact le_meet_1dce hG hμ _ _ y z le_rfl
        (le_trans_1dce hG (meet_le_left_1dce hμ m z) hmy) (meet_le_right_1dce hμ m z)
    · exact le_meet_1dce hG hμ _ _ m z le_rfl hbm hbz
  have hmed_m : hellmuthIsTripleMedian G x y z m := by
    have hxy : G.dist x y + 2 * h1dce G μ a = h1dce G μ x + h1dce G μ y := dist_eq_sub_meet_1dce hμ x y
    have hyz : G.dist y z + 2 * h1dce G μ b = h1dce G μ y + h1dce G μ z := dist_eq_sub_meet_1dce hμ y z
    have hxz : G.dist x z + 2 * h1dce G μ w = h1dce G μ x + h1dce G μ z := by
      have := dist_eq_sub_meet_1dce hμ x z; rwa [hcw] at this
    have hmx := dist_eq_sub_meet_1dce hμ m x
    have hmz := dist_eq_sub_meet_1dce hμ m z
    rw [hmx_eq, G.dist_comm (u := m) (v := x)] at hmx
    rw [hmz_eq] at hmz
    have hmy_eq : h1dce G μ m + G.dist m y = h1dce G μ y := hmy
    have hmy_eq2 : h1dce G μ m + G.dist y m = h1dce G μ y := by rwa [G.dist_comm (u := y) (v := m)]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  refine ⟨m, hmed_m, fun m' hm' => ?_⟩
  rcases hm' with ⟨h1, h2, h3⟩
  set ux := meet1dce G μ hμ x m'
  set uy := meet1dce G μ hμ y m'
  set uz := meet1dce G μ hμ z m'
  have hxy : G.dist x y + 2 * h1dce G μ a = h1dce G μ x + h1dce G μ y := dist_eq_sub_meet_1dce hμ x y
  have hyz : G.dist y z + 2 * h1dce G μ b = h1dce G μ y + h1dce G μ z := dist_eq_sub_meet_1dce hμ y z
  have hxz : G.dist x z + 2 * h1dce G μ w = h1dce G μ x + h1dce G μ z := by
    have := dist_eq_sub_meet_1dce hμ x z; rwa [hcw] at this
  have hxm' : G.dist x m' + 2 * h1dce G μ ux = h1dce G μ x + h1dce G μ m' := dist_eq_sub_meet_1dce hμ x m'
  have hym' : G.dist y m' + 2 * h1dce G μ uy = h1dce G μ y + h1dce G μ m' := dist_eq_sub_meet_1dce hμ y m'
  have hzm' : G.dist z m' + 2 * h1dce G μ uz = h1dce G μ z + h1dce G μ m' := dist_eq_sub_meet_1dce hμ z m'
  rw [G.dist_comm (u := m') (v := y)] at h1
  rw [G.dist_comm (u := m') (v := z)] at h2 h3
  have heq1 : h1dce G μ m' + h1dce G μ a = h1dce G μ ux + h1dce G μ uy := by omega
  have heq2 : h1dce G μ m' + h1dce G μ b = h1dce G μ uy + h1dce G μ uz := by omega
  have heq3 : h1dce G μ m' + h1dce G μ w = h1dce G μ ux + h1dce G μ uz := by omega
  have ha_le_m' : le1dce G μ a m' := by
    obtain ⟨jxy, huxj, huyj, hjxylub⟩ := exists_join_1dce hG hμ ⟨m', meet_le_right_1dce hμ x m', meet_le_right_1dce hμ y m'⟩
    have hjxym' : le1dce G μ jxy m' := hjxylub m' (meet_le_right_1dce hμ x m') (meet_le_right_1dce hμ y m')
    have hjxyh := height_join_1dce hG hμ hnoQ3 _ ux uy jxy huxj huyj hjxylub le_rfl
    have huxuy_le_a : le1dce G μ (meet1dce G μ hμ ux uy) a :=
      le_meet_1dce hG hμ _ _ x y le_rfl
        (le_trans_1dce hG (meet_le_left_1dce hμ ux uy) (meet_le_left_1dce hμ x m'))
        (le_trans_1dce hG (meet_le_right_1dce hμ ux uy) (meet_le_left_1dce hμ y m'))
    have huxuy_eq_a : meet1dce G μ hμ ux uy = a := by
      dsimp [le1dce] at hjxym' huxuy_le_a
      exact (dist_eq_zero_iff_1dce hG).mp (by omega)
    rw [← huxuy_eq_a]
    exact le_trans_1dce hG (meet_le_left_1dce hμ ux uy) (meet_le_right_1dce hμ x m')
  have hb_le_m' : le1dce G μ b m' := by
    obtain ⟨jyz, huyj, huzj, hjyzlub⟩ := exists_join_1dce hG hμ ⟨m', meet_le_right_1dce hμ y m', meet_le_right_1dce hμ z m'⟩
    have hjyzm' : le1dce G μ jyz m' := hjyzlub m' (meet_le_right_1dce hμ y m') (meet_le_right_1dce hμ z m')
    have hjyzh := height_join_1dce hG hμ hnoQ3 _ uy uz jyz huyj huzj hjyzlub le_rfl
    have huyuz_le_b : le1dce G μ (meet1dce G μ hμ uy uz) b :=
      le_meet_1dce hG hμ _ _ y z le_rfl
        (le_trans_1dce hG (meet_le_left_1dce hμ uy uz) (meet_le_left_1dce hμ y m'))
        (le_trans_1dce hG (meet_le_right_1dce hμ uy uz) (meet_le_left_1dce hμ z m'))
    have huyuz_eq_b : meet1dce G μ hμ uy uz = b := by
      dsimp [le1dce] at hjyzm' huyuz_le_b
      exact (dist_eq_zero_iff_1dce hG).mp (by omega)
    rw [← huyuz_eq_b]
    exact le_trans_1dce hG (meet_le_left_1dce hμ uy uz) (meet_le_right_1dce hμ y m')
  have hm_le_m' : le1dce G μ m m' := hmlub m' ha_le_m' hb_le_m'
  by_cases hhm_eq : h1dce G μ m = h1dce G μ m'
  · dsimp [le1dce] at hm_le_m'
    exact ((dist_eq_zero_iff_1dce hG).mp (by omega)).symm
  · exfalso
    have hm_lt_m' : h1dce G μ m < h1dce G μ m' := by dsimp [le1dce] at hm_le_m'; omega
    have hm_le_uy : le1dce G μ m uy := le_meet_1dce hG hμ _ m y m' le_rfl hmy hm_le_m'
    obtain ⟨vx, huxvx, hmvx, hvxlub⟩ := exists_join_1dce hG hμ ⟨m', meet_le_right_1dce hμ x m', hm_le_m'⟩
    have hvxm' : le1dce G μ vx m' := hvxlub m' (meet_le_right_1dce hμ x m') hm_le_m'
    have huxm_eq_a : meet1dce G μ hμ ux m = a := by
      apply le_antisymm_1dce hG
      · exact le_meet_1dce hG hμ _ _ x y le_rfl
          (le_trans_1dce hG (meet_le_left_1dce hμ ux m) (meet_le_left_1dce hμ x m'))
          (le_trans_1dce hG (meet_le_right_1dce hμ ux m) hmy)
      · exact le_meet_1dce hG hμ _ _ ux m le_rfl
          (le_meet_1dce hG hμ _ a x m' le_rfl hax ha_le_m') ham
    have hvxh : h1dce G μ vx + h1dce G μ a = h1dce G μ ux + h1dce G μ m := by
      have := height_join_1dce hG hμ hnoQ3 _ ux m vx huxvx hmvx hvxlub le_rfl
      rwa [huxm_eq_a] at this
    obtain ⟨vz, huzvz, hmvz, hvzlub⟩ := exists_join_1dce hG hμ ⟨m', meet_le_right_1dce hμ z m', hm_le_m'⟩
    have hvzm' : le1dce G μ vz m' := hvzlub m' (meet_le_right_1dce hμ z m') hm_le_m'
    have huzm_eq_b : meet1dce G μ hμ uz m = b := by
      apply le_antisymm_1dce hG
      · exact le_meet_1dce hG hμ _ _ y z le_rfl
          (le_trans_1dce hG (meet_le_right_1dce hμ uz m) hmy)
          (le_trans_1dce hG (meet_le_left_1dce hμ uz m) (meet_le_left_1dce hμ z m'))
      · exact le_meet_1dce hG hμ _ _ uz m le_rfl
          (le_meet_1dce hG hμ _ b z m' le_rfl hbz hb_le_m') hbm
    have hvzh : h1dce G μ vz + h1dce G μ b = h1dce G μ uz + h1dce G μ m := by
      have := height_join_1dce hG hμ hnoQ3 _ uz m vz huzvz hmvz hvzlub le_rfl
      rwa [huzm_eq_b] at this
    have hvy_gt : h1dce G μ m < h1dce G μ uy := by omega
    have hvx_gt : h1dce G μ m < h1dce G μ vx := by omega
    have hvz_gt : h1dce G μ m < h1dce G μ vz := by omega
    have huxuy_le_a : le1dce G μ (meet1dce G μ hμ ux uy) a :=
      le_meet_1dce hG hμ _ _ x y le_rfl
        (le_trans_1dce hG (meet_le_left_1dce hμ ux uy) (meet_le_left_1dce hμ x m'))
        (le_trans_1dce hG (meet_le_right_1dce hμ ux uy) (meet_le_left_1dce hμ y m'))
    have huyuz_le_b : le1dce G μ (meet1dce G μ hμ uy uz) b :=
      le_meet_1dce hG hμ _ _ y z le_rfl
        (le_trans_1dce hG (meet_le_left_1dce hμ uy uz) (meet_le_left_1dce hμ y m'))
        (le_trans_1dce hG (meet_le_right_1dce hμ uy uz) (meet_le_left_1dce hμ z m'))
    have huxuz_le_w : le1dce G μ (meet1dce G μ hμ ux uz) w := by
      rw [← hcw]
      exact le_meet_1dce hG hμ _ _ x z le_rfl
        (le_trans_1dce hG (meet_le_left_1dce hμ ux uz) (meet_le_left_1dce hμ x m'))
        (le_trans_1dce hG (meet_le_right_1dce hμ ux uz) (meet_le_left_1dce hμ z m'))
    have hmeet_vxy : meet1dce G μ hμ vx uy = m := by
      obtain ⟨j1, h1, h2, hlub⟩ := exists_join_1dce hG hμ ⟨m', hvxm', meet_le_right_1dce hμ y m'⟩
      have hj1m' : le1dce G μ j1 m' := hlub m' hvxm' (meet_le_right_1dce hμ y m')
      have hj1h := height_join_1dce hG hμ hnoQ3 _ vx uy j1 h1 h2 hlub le_rfl
      have hge1 : h1dce G μ ux + h1dce G μ uy ≤ h1dce G μ j1 + h1dce G μ (meet1dce G μ hμ ux uy) :=
        join_height_ge_1dce hG hμ (le_trans_1dce hG huxvx h1) h2
      have hle_m := le_meet_1dce hG hμ _ m vx uy le_rfl hmvx hm_le_uy
      dsimp [le1dce] at hj1m' hle_m huxuy_le_a
      exact ((dist_eq_zero_iff_1dce hG).mp (by omega)).symm
    have hmeet_vyz : meet1dce G μ hμ uy vz = m := by
      obtain ⟨j2, h1, h2, hlub⟩ := exists_join_1dce hG hμ ⟨m', meet_le_right_1dce hμ y m', hvzm'⟩
      have hj2m' : le1dce G μ j2 m' := hlub m' (meet_le_right_1dce hμ y m') hvzm'
      have hj2h := height_join_1dce hG hμ hnoQ3 _ uy vz j2 h1 h2 hlub le_rfl
      have hge2 : h1dce G μ uy + h1dce G μ uz ≤ h1dce G μ j2 + h1dce G μ (meet1dce G μ hμ uy uz) :=
        join_height_ge_1dce hG hμ h1 (le_trans_1dce hG huzvz h2)
      have hle_m := le_meet_1dce hG hμ _ m uy vz le_rfl hm_le_uy hmvz
      dsimp [le1dce] at hj2m' hle_m huyuz_le_b
      exact ((dist_eq_zero_iff_1dce hG).mp (by omega)).symm
    have hmeet_vxz : meet1dce G μ hμ vx vz = m := by
      obtain ⟨j3, h1, h2, hlub⟩ := exists_join_1dce hG hμ ⟨m', hvxm', hvzm'⟩
      have hj3m' : le1dce G μ j3 m' := hlub m' hvxm' hvzm'
      have hj3h := height_join_1dce hG hμ hnoQ3 _ vx vz j3 h1 h2 hlub le_rfl
      have hge3 : h1dce G μ ux + h1dce G μ uz ≤ h1dce G μ j3 + h1dce G μ (meet1dce G μ hμ ux uz) :=
        join_height_ge_1dce hG hμ (le_trans_1dce hG huxvx h1) (le_trans_1dce hG huzvz h2)
      have hle_m := le_meet_1dce hG hμ _ m vx vz le_rfl hmvx hmvz
      dsimp [le1dce] at hj3m' hle_m huxuz_le_w
      exact ((dist_eq_zero_iff_1dce hG).mp (by omega)).symm
    obtain ⟨p1, hp1_adj, hp1_le, hp1h⟩ := exists_upper_cover_1dce hG hmvx hvx_gt
    obtain ⟨p2, hp2_adj, hp2_le, hp2h⟩ := exists_upper_cover_1dce hG hm_le_uy hvy_gt
    obtain ⟨p3, hp3_adj, hp3_le, hp3h⟩ := exists_upper_cover_1dce hG hmvz hvz_gt
    have hp12 : p1 ≠ p2 := fun heq => by
      subst heq
      have := le_meet_1dce hG hμ _ p1 vx uy le_rfl hp1_le hp2_le
      rw [hmeet_vxy] at this; dsimp [le1dce] at this; omega
    have hp13 : p1 ≠ p3 := fun heq => by
      subst heq
      have := le_meet_1dce hG hμ _ p1 vx vz le_rfl hp1_le hp3_le
      rw [hmeet_vxz] at this; dsimp [le1dce] at this; omega
    have hp23 : p2 ≠ p3 := fun heq => by
      subst heq
      have := le_meet_1dce hG hμ _ p2 uy vz le_rfl hp2_le hp3_le
      rw [hmeet_vyz] at this; dsimp [le1dce] at this; omega
    exact no_three_upper_covers_1dce hG hμ hnoQ3 hnoK23
      hp1_adj hp2_adj hp3_adj hp1h hp2h hp3h hp12 hp13 hp23
      ⟨m', le_trans_1dce hG hp1_le hvxm', le_trans_1dce hG hp2_le (meet_le_right_1dce hμ y m')⟩
      ⟨m', le_trans_1dce hG hp1_le hvxm', le_trans_1dce hG hp3_le hvzm'⟩
      ⟨m', le_trans_1dce hG hp2_le (meet_le_right_1dce hμ y m'), le_trans_1dce hG hp3_le hvzm'⟩

private lemma triple_median_rot_1dce {V : Type u} {G : SimpleGraph V} {x y z m : V} :
    hellmuthIsTripleMedian G x y z m ↔ hellmuthIsTripleMedian G y z x m := by
  dsimp [hellmuthIsTripleMedian]
  have hxy : G.dist x y = G.dist y x := G.dist_comm
  have hxz : G.dist x z = G.dist z x := G.dist_comm
  have hxm : G.dist x m = G.dist m x := G.dist_comm
  have hym : G.dist y m = G.dist m y := G.dist_comm
  have hzm : G.dist z m = G.dist m z := G.dist_comm
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ G k hk hG ⟨e⟩ hnot
  by_contra hno
  have hnoQ3 : ¬ Nonempty (hellmuthDeletedCube ↪g G) := fun h => hno (Or.inl h)
  have hnoK23 : ¬ Nonempty (completeBipartiteGraph (Fin 2) (Fin 3) ↪g G) := fun h => hno (Or.inr h)
  let μ := (e ⟨0, hk⟩).val
  have hμ : hellmuthIsMedico G μ := (e ⟨0, hk⟩).property
  apply hnot
  intro x y z
  set a := meet1dce G μ hμ x y
  set b := meet1dce G μ hμ y z
  set c := meet1dce G μ hμ x z
  set w := meet1dce G μ hμ a b
  have hwa : le1dce G μ w a := meet_le_left_1dce hμ a b
  have hwb : le1dce G μ w b := meet_le_right_1dce hμ a b
  have hwc : le1dce G μ w c := le_meet_1dce hG hμ _ w x z le_rfl
    (le_trans_1dce hG hwa (meet_le_left_1dce hμ x y))
    (le_trans_1dce hG hwb (meet_le_right_1dce hμ y z))
  have h_ac : meet1dce G μ hμ a c = w := by
    apply le_antisymm_1dce hG
    · exact le_meet_1dce hG hμ _ _ a b le_rfl (meet_le_left_1dce hμ a c)
        (le_meet_1dce hG hμ _ _ y z le_rfl
          (le_trans_1dce hG (meet_le_left_1dce hμ a c) (meet_le_right_1dce hμ x y))
          (le_trans_1dce hG (meet_le_right_1dce hμ a c) (meet_le_right_1dce hμ x z)))
    · exact le_meet_1dce hG hμ _ _ a c le_rfl hwa hwc
  have h_bc : meet1dce G μ hμ b c = w := by
    apply le_antisymm_1dce hG
    · exact le_meet_1dce hG hμ _ _ a b le_rfl
        (le_meet_1dce hG hμ _ _ x y le_rfl
          (le_trans_1dce hG (meet_le_right_1dce hμ b c) (meet_le_left_1dce hμ x z))
          (le_trans_1dce hG (meet_le_left_1dce hμ b c) (meet_le_left_1dce hμ y z)))
        (meet_le_left_1dce hμ b c)
    · exact le_meet_1dce hG hμ _ _ b c le_rfl hwb hwc
  by_cases hcw : c = w
  · exact unique_median_of_c_eq_w_1dce hG hμ hnoQ3 hnoK23 x y z hcw
  by_cases haw : a = w
  · have hrot := unique_median_of_c_eq_w_1dce hG hμ hnoQ3 hnoK23 y z x (by
      rw [meet_comm_1dce hμ y x, show meet1dce G μ hμ x y = a from rfl,
          show meet1dce G μ hμ y z = b from rfl, meet_comm_1dce hμ z x,
          show meet1dce G μ hμ x z = c from rfl, h_bc, haw])
    obtain ⟨m, hm, huniq⟩ := hrot
    exact ⟨m, triple_median_rot_1dce.mpr hm, fun m' hm' => huniq m' (triple_median_rot_1dce.mp hm')⟩
  by_cases hbw : b = w
  · have hrot := unique_median_of_c_eq_w_1dce hG hμ hnoQ3 hnoK23 z x y (by
      rw [meet_comm_1dce hμ z y, show meet1dce G μ hμ y z = b from rfl,
          meet_comm_1dce hμ z x, show meet1dce G μ hμ x z = c from rfl,
          show meet1dce G μ hμ x y = a from rfl, meet_comm_1dce hμ c a, h_ac, hbw])
    obtain ⟨m, hm, huniq⟩ := hrot
    exact ⟨m, triple_median_rot_1dce.mpr (triple_median_rot_1dce.mpr hm),
      fun m' hm' => huniq m' (triple_median_rot_1dce.mp (triple_median_rot_1dce.mp hm'))⟩
  exfalso
  have hlt_a : h1dce G μ w < h1dce G μ a := by
    dsimp [le1dce] at hwa
    have h0 : G.dist w a ≠ 0 := fun h => haw ((dist_eq_zero_iff_1dce hG).mp h).symm
    omega
  have hlt_b : h1dce G μ w < h1dce G μ b := by
    dsimp [le1dce] at hwb
    have h0 : G.dist w b ≠ 0 := fun h => hbw ((dist_eq_zero_iff_1dce hG).mp h).symm
    omega
  have hlt_c : h1dce G μ w < h1dce G μ c := by
    dsimp [le1dce] at hwc
    have h0 : G.dist w c ≠ 0 := fun h => hcw ((dist_eq_zero_iff_1dce hG).mp h).symm
    omega
  obtain ⟨u1, hu1_adj, hu1_le, hu1h⟩ := exists_upper_cover_1dce hG hwa hlt_a
  obtain ⟨u2, hu2_adj, hu2_le, hu2h⟩ := exists_upper_cover_1dce hG hwb hlt_b
  obtain ⟨u3, hu3_adj, hu3_le, hu3h⟩ := exists_upper_cover_1dce hG hwc hlt_c
  have h12 : u1 ≠ u2 := fun heq => by
    subst heq
    have := le_meet_1dce hG hμ _ u1 a b le_rfl hu1_le hu2_le
    change le1dce G μ u1 w at this
    dsimp [le1dce] at this; omega
  have h13 : u1 ≠ u3 := fun heq => by
    subst heq
    have := le_meet_1dce hG hμ _ u1 a c le_rfl hu1_le hu3_le
    rw [h_ac] at this; dsimp [le1dce] at this; omega
  have h23 : u2 ≠ u3 := fun heq => by
    subst heq
    have := le_meet_1dce hG hμ _ u2 b c le_rfl hu2_le hu3_le
    rw [h_bc] at this; dsimp [le1dce] at this; omega
  exact no_three_upper_covers_1dce hG hμ hnoQ3 hnoK23
    hu1_adj hu2_adj hu3_adj hu1h hu2h hu3h h12 h13 h23
    ⟨y, le_trans_1dce hG hu1_le (meet_le_right_1dce hμ x y), le_trans_1dce hG hu2_le (meet_le_left_1dce hμ y z)⟩
    ⟨x, le_trans_1dce hG hu1_le (meet_le_left_1dce hμ x y), le_trans_1dce hG hu3_le (meet_le_left_1dce hμ x z)⟩
    ⟨z, le_trans_1dce hG hu2_le (meet_le_right_1dce hμ y z), le_trans_1dce hG hu3_le (meet_le_right_1dce hμ x z)⟩
